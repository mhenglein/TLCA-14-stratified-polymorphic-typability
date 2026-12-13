import FrontierResearch.BindingGood
import FrontierResearch.BindingView
import FrontierResearch.BindingProbes

namespace FrontierResearch.Binding
open Term Silent Switch

theorem pairFacts (l : i < d + r) (s : j < d + r) :
    Scoped d (wrap r (.app (.var i) (.var j))) ∧
    Normal d (wrap r (.app (.var i) (.var j))) ∧
    Final (wrap r (.app (.var i) (.var j))) := by
  induction r generalizing d with
  | zero =>
    refine ⟨⟨l,s⟩,.head (.app (.var l) (.head (.var s))),?_⟩
    intro p v b
    cases b with
    | fn q | arg q => exact Final.var q
  | succ r ih =>
    obtain ⟨a,b,c⟩ := ih (d := d+1) (by omega) (by omega)
    exact ⟨a,.lam b,c.lam⟩

theorem receiverClosed (k j : Nat) : Scoped 0 (receiver k j) := by
  have p := (firstScoped k).ren (ρ := id) (k := 1) (by simp)
  rw [renId] at p
  exact ⟨Hidden.scopedTrail j ⟨Nat.zero_lt_one,Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,p⟩

/-- Distinct judgements for the same computation. The order threshold
can be arbitrarily high even for a single fixed collision. -/
def Gap (R : Term → Term → Prop) (k : Nat) : Prop :=
  ∃ a b, Scoped 0 a ∧ Scoped 0 b ∧ Protected R a b ∧
    ∀ n, 2 ≤ n → (Typable n a ↔ k+2 ≤ n) ∧ Typable n b

theorem separate (k : Nat) (c : Compatible R) (lt : i < j) (r : R (U i j) (V i j)) :
    Gap R k := by
  have ch := receiverClosed k j
  have l : i < 0 + (j+1) := by omega
  have s : j < 0 + (j+1) := by omega
  obtain ⟨x,nx,fx⟩ := pairFacts l s
  obtain ⟨y,_,fy⟩ := pairFacts s l
  have sh : Silent.Shape (U i j) (V i j) := by
    have t : ∀ d, Silent.Shape (wrap d (.app (.var i) (.var j)))
        (wrap d (.app (.var j) (.var i))) := by
      intro d
      induction d with
      | zero => exact ⟨True.intro,True.intro⟩
      | succ _ ih => exact ih
    exact t (j+1)
  refine ⟨_,_,closed k ch x y,closed k ch y y,guardedPair k c ch x y fx fy sh r,?_⟩
  intro n pos
  have hv := monotone pos (good k lt)
  refine ⟨⟨?_,?_⟩,(unguard pos).mpr ((twin k pos).mpr hv)⟩
  · intro h
    by_cases le : n ≤ k+1
    · exact bad lt (bothUses (by omega) le h.argument).1
    · omega
  · intro hi
    exact (unguard pos).mpr ((independent hi).mpr ⟨monotone (by omega) (normalOne nx),hv⟩)

/-- A positive certificate that still needs at least r input queries,
even with all contextual observations available for free. -/
theorem Gap.queries (c : Compatible R) (g : Gap R n) (pos : 2 ≤ n) :
    ∃ w : Nat, 0 < w ∧ ∀ r, ∃ a, Scoped 0 a ∧ Typable n a ∧ size a = 2 + r * w ∧
      ∀ ps : List (List Side), ps.length < r →
        ∃ b, Scoped 0 b ∧ ¬ Typable n b ∧ Tests R b a ∧
          ∀ p ∈ ps, probe b p = probe a p := by
  obtain ⟨a,b,x,y,t,d⟩ := g
  have no : ¬ Typable n a := fun h => by have := (d n pos).1.mp h; omega
  exact ⟨size b + 2,by omega,linear (by omega) c y x (d n pos).2 no t⟩

/-- An information question. The predicate need not be computable. -/
def Determines (R : Term → Term → Prop) (n : Nat) : Prop :=
  ∃ P : Term → Prop, (∀ t, Scoped 0 t → (P t ↔ Typable n t)) ∧
    ∀ a b, Scoped 0 a → Scoped 0 b → Tests R a b → (P a ↔ P b)

theorem necessary (pos : 2 ≤ n) (c : Compatible R) (d : Determines R n) (lt : i < j) :
    ¬ R (U i j) (V i j) := by
  intro r
  obtain ⟨P,h,w⟩ := d
  obtain ⟨a,b,x,y,q,g⟩ := separate n c lt r
  have z := (h a x).mp ((w a b x y (q.tests c)).mpr ((h b y).mpr (g n pos).2))
  have := (g n pos).1.mp z
  omega

variable {α : Type} {f : Nat → α}

theorem compatible (f : Nat → α) : Compatible (View f) :=
  ⟨View.refl f,fun h => h.lam,fun h k => h.app k⟩

theorem collision (k : Nat) (lt : i < j) (e : f i = f j) : Gap (View f) k :=
  separate k (compatible f) lt (View.swapped lt e)

/-- Necessity holds for every fixed order. Sufficiency is about
information alone. The initial labelled tree already gives the term. -/
theorem boundary (pos : 2 ≤ n) (f : Nat → α) :
    Determines (View f) n ↔ ∀ ⦃i j⦄, f i = f j → i = j := by
  constructor
  · intro d i j e
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact necessary pos (compatible f) d lt (View.swapped lt e)
    · exact necessary pos (compatible f) d gt (View.swapped gt e.symm)
  · intro inj
    refine ⟨Typable n,fun _ _ => Iff.rfl,?_⟩
    intro a b _ _ t
    obtain ⟨_,h,_,p⟩ := t (.var 0)
    have eq : a = b := (p h).eq inj
    rw [eq]

theorem finiteLabels (pos : 2 ≤ n) (f : Nat → Fin m) :
    ¬ Determines (View f) n := by
  intro d
  have inj := (boundary pos f).mp d
  have nodup : ((List.range (m+1)).map f).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun h e => h (inj e)))
  have h := nodup.length_le_of_subset (l₂ := List.finRange m) (fun _ _ => List.mem_finRange _)
  simp at h
  omega

/-- Even knowing all indices except for a single adjacent ambiguity fails. -/
theorem adjacent : ¬ Determines (View (fun i => if i = 1 then 0 else i)) 2 := by
  intro h
  exact Nat.zero_ne_one ((boundary (by decide : 2 ≤ 2) _).mp h (i := 0) (j := 1) rfl)

theorem exactLinks (pos : 2 ≤ n) : Determines (View (id : Nat → Nat)) n :=
  (boundary pos _).mpr (fun _ _ h => h)

/-- At any fixed collision the needed number of exact input queries
grows linearly on a family of closed positive inputs. -/
theorem queryLowerBound (pos : 2 ≤ n) (lt : i < j) (e : f i = f j) :
    ∃ w : Nat, 0 < w ∧ ∀ r, ∃ a, Scoped 0 a ∧ Typable n a ∧ size a = 2 + r * w ∧
      ∀ ps : List (List Side), ps.length < r →
        ∃ b, Scoped 0 b ∧ ¬ Typable n b ∧ Tests (View f) b a ∧
          ∀ p ∈ ps, probe b p = probe a p :=
  (collision n lt e).queries (compatible f) pos

end FrontierResearch.Binding
