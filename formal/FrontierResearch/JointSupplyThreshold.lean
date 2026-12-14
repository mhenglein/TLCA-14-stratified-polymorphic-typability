import FrontierResearch.JointSupplyConflict

namespace FrontierResearch.JointSupply
open Term Ty Shell

def scheme (j x : Nat) (y : Ty) :=
  Ty.all ((Ty.arr (arrows y j (.atom x)) (.atom x)).close x 0)

theorem arrowsClosed (j) (cy : Closed y) (cb : Closed b) : Closed (arrows y j b) := by
  induction j with
  | zero => exact cb
  | succ _ ih => exact ⟨cy,ih⟩

theorem arrowsOpen (j x) (u : Ty) (cy : Closed y) (fy : y.ok (.fresh x)) :
    openAt u 0 ((arrows y j (.atom x)).close x 0) = arrows y j u ∧
    depth x (arrows y j (.atom x)) = j+1 := by
  induction j with
  | zero => simp [Shell.arrows,Ty.close,Ty.openAt,depth]
  | succ j ih =>
    rw [Shell.arrows,Ty.close,noClose fy,Ty.openAt,(unchanged cy).1,ih.1,
      depth,depthFresh fy,ih.2]
    simp [Shell.arrows,forkCost]

theorem chooseAt (pos : j+2 ≤ n) (c : Closed y) (f : y.ok (.fresh x)) (u : Closed b)
    (h : Deriv n Γ t (scheme j x y)) :
    Deriv n Γ t (.arr (arrows y j b) b) := by
  have cy := arrowsClosed j c (b := .atom x) True.intro
  obtain ⟨e,l⟩ := arrowsOpen j _ b c f
  have d : ((Ty.arr (arrows y j (.atom x)) (.atom x)).close x 0).level 0 ≤ n := by
    have cl : Closed (.arr (arrows y j (.atom x)) (.atom x)) := ⟨cy,True.intro⟩
    rw [levelClose cl,depth,l]
    simp [forkCost,depth]
    omega
  have v := Deriv.inst h d u
  simpa only [Ty.close,Ty.openAt,e,if_true] using v

/-- One fewer argument to x permits a fresh return type at each use. -/
theorem flexible (j : Nat) (c : Clean (.scope 0) Γ) (pos : j+2 ≤ n)
    (u : Γ[2]? = some y) (h : Γ[0]? = some a) (k : Γ[1]? = some b) :
    Deriv n Γ (trial j j j) b := by
  obtain ⟨x,f⟩ := pickFresh Γ
  have cy := c _ (List.mem_of_getElem? u)
  have fy := f _ (List.mem_of_getElem? u)
  have ca := c _ (List.mem_of_getElem? h)
  have cb := c _ (List.mem_of_getElem? k)
  have supplier : Deriv n Γ (.lam (many j)) (scheme j x y) :=
    .gen f (fnMany j (arrowsClosed _ cy True.intro) u)
  have cl := supplier.closed c
  have c' : Clean (.scope 0) (_ :: Γ) := List.forall_mem_cons.mpr ⟨cl,c⟩
  have c'' : Clean (.scope 0) (a :: _ :: Γ) := List.forall_mem_cons.mpr ⟨ca,c'⟩
  exact .app (.lam cl (.app (.lam ca
    (.app (chooseAt pos cy fy cb (.var rfl)) (holdName 3 j c'' k cy)))
    (.app (chooseAt pos cy fy ca (.var rfl)) (holdName 1 j c' h cy)))) supplier

theorem succeedsAbove (r : Nat → Nat) (j) (pos : j+2 ≤ n) :
    Typable n (original 3 r [trial j j j,probe]) := by
  apply listOf (by omega) (exampleSeeds _)
  intro Γ c x
  have h := x 0 (by decide)
  have k := x 1 (by decide)
  have l := x 2 (by decide)
  simp only [exampleTypes,three] at h k l
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨_,flexible j c pos l h k⟩
  · exact ⟨_,.app (.var h) (.var l)⟩

/-- A single fixed term, with distinct arities, fails until the next order.
The guard on the number of inputs is sharp even with the full delay. -/
theorem threshold {r : Nat → Nat} (p) (l : ∀ i, i < 3 → p+2 ≤ r i+1)
    (ne : r 0 ≠ r 1) (pos : 1 ≤ n) :
    Contact.Local.decideTerm n (original 3 r [trial (p+1) (p+1) (p+1),probe]) = true ↔
      p+3 ≤ n := by
  rw [Contact.Local.exactDecision pos]
  refine ⟨?_,succeedsAbove _ _⟩
  intro h
  apply Classical.byContradiction
  intro hn
  apply ne
  rw [← conflictExtra p l,Contact.Local.exactDecision (by omega)]
  exact monotone (by omega) h

/-- One fewer application on the parameter path gives a false negative
for this particular graph with j delays, including j=0 at order two.
Arity hypotheses are at the order where the comparison fails. -/
theorem pathSharp {r : Nat → Nat} (j) (l : ∀ i, i < 3 → j+2 ≤ r i+1)
    (ne : r 0 ≠ r 1) :
    Contact.Local.decideTerm (j+2) (original 3 r [trial j j j,probe]) = true ∧
      ¬ test (j+2) r [trialGraph j j j,probeGraph] := by
  refine ⟨(Contact.Local.exactDecision (by omega) _).mpr (succeedsAbove _ _ (by omega)),?_⟩
  rw [← pass_iff (by omega) l]
  rintro ⟨_,g,h⟩
  obtain ⟨⟨_,a⟩,v⟩ := List.forall_mem_cons.mp h
  obtain ⟨_,z⟩ := (List.forall_mem_cons.mp v).1
  exact ne ((trialNecessary g a).2 rfl (.inl (probeLong g z)))

end FrontierResearch.JointSupply
