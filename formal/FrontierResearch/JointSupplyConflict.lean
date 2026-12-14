import FrontierResearch.JointSupplyPositive

namespace FrontierResearch.JointSupply
open Term Ty Shell MixedLower

def probe := Term.app (.var 0) (.var 2)
def probeGraph : Expr 3 := .join (.slot 0) (.slot 2)

theorem compileProbe (p) : Compile p (plain 3) probe probeGraph :=
  .join (.slot (s := plain 3) (i := 0) rfl) (.slot (s := plain 3) (i := 2) rfl)

theorem probeLong {s : Fin 3 → Series} (g : Seed n r s)
    (h : Read n s probeGraph b) : (s 0).long 0 := by
  cases h with
  | join _ f _ _ c =>
    cases f with
    | slot _ l => exact (backCall (g _).1 l c _ (g _).2).1

theorem compatible {r : Nat → Nat} (e : r 0 = r 1) (pos : 1 ≤ n)
    (w : d = j ∨ d+1 = j) (u : ts = [] ∨ ts = [probe]) :
    Typable n (original 3 r (trial j d d :: ts)) := by
  apply listOf pos (exampleSeeds _)
  intro Γ c x
  have h := x 0 (by decide)
  have k := x 1 (by decide)
  have l := x 2 (by decide)
  simp only [exampleTypes,three,← e] at h k l
  rw [List.forall_mem_cons]
  constructor
  · rcases w with rfl|rfl
    · exact ⟨_,typeTrial _ _ rfl c h k l⟩
    · exact ⟨_,typeTrial _ _ (arrowsLast _ _ _).symm c h k l⟩
  · rcases u with rfl|rfl
    · simp
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨_,.app (.var h) (.var l)⟩

/-- At order n = p+2 the shared input receives p+1 arguments. With p
delays, equality is forced even with no other use of the three slots. -/
theorem conflict {r : Nat → Nat} (p) (l : ∀ i, i < 3 → p+2 ≤ r i+1) :
    Contact.Local.decideTerm (p+2) (original 3 r [trial (p+1) p p]) = true ↔ r 0 = r 1 := by
  rw [Contact.Local.exactDecision (by omega)]
  refine ⟨?_,fun e => compatible e (by omega) (.inr rfl) (.inl rfl)⟩
  have w : Compiled p 3 _ _ := .cons (compileTrial p (d := p) (e := p) (Nat.le_refl _) (Nat.le_refl _)) .nil
  rw [direct (n := p+2) w (by omega) l,← pass_iff (by omega) l]
  rintro ⟨_,g,h⟩
  obtain ⟨_,a⟩ := (List.forall_mem_cons.mp h).1
  exact (trialNecessary g a).2 rfl (.inr rfl)

/-- With one more delay the two marks meet in a skipped position.
The extra entry forces agreement there. -/
theorem conflictExtra {r : Nat → Nat} (p) (l : ∀ i, i < 3 → p+2 ≤ r i+1) :
    Contact.Local.decideTerm (p+2)
      (original 3 r [trial (p+1) (p+1) (p+1),probe]) = true ↔ r 0 = r 1 := by
  rw [Contact.Local.exactDecision (by omega)]
  refine ⟨?_,fun e => compatible e (by omega) (.inl rfl) (.inr rfl)⟩
  have w : Compiled p 3 _ _ := .cons (compileTrial p (d := p+1) (e := p+1)
    (by omega) (by omega)) (.cons (compileProbe p) .nil)
  rw [direct (n := p+2) w (by omega) l,← pass_iff (by omega) l]
  rintro ⟨_,g,h⟩
  obtain ⟨⟨_,a⟩,v⟩ := List.forall_mem_cons.mp h
  obtain ⟨_,z⟩ := (List.forall_mem_cons.mp v).1
  exact (trialNecessary g a).2 rfl (.inl (probeLong g z))

/-- Keep the same three slots and probe, but use two copies of the
abstraction, one at each call. There is no longer any arity condition. -/
theorem separate (r : Nat → Nat) (j) (pos : 1 ≤ n) :
    Contact.Local.decideTerm n (original 3 r
      [.app (.lam (many j)) (delay 0 j),.app (.lam (many j)) (delay 1 j),probe]) = true := by
  rw [Contact.Local.exactDecision pos]
  apply listOf pos (exampleSeeds _)
  intro Γ c x
  have h := x 0 (by decide)
  have k := x 1 (by decide)
  have l := x 2 (by decide)
  simp only [exampleTypes,three] at h k l
  have cy := selectorClosed (r 2)
  have a := holdName (n := n) 0 j c h cy
  have b := holdName (n := n) 1 j c k cy
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨_,.app (fnMany j (a.closed c) l) a⟩
  · exact ⟨_,.app (fnMany j (b.closed c) l) b⟩
  · exact ⟨_,.app (.var h) (.var l)⟩

end FrontierResearch.JointSupply
