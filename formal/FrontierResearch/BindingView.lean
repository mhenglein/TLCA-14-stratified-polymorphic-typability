import FrontierResearch.Hidden

namespace FrontierResearch.Binding
open Term Silent

variable {α : Type} {f : Nat → α}

/-- Count at every lambda. For repeated uses retain every address. -/
def SameUses (a b : Term) : Prop :=
  (Uses 0 a).length = (Uses 0 b).length ∧ (2 ≤ (Uses 0 a).length → Uses 0 a = Uses 0 b)

/-- Label each leaf by its index and compare corresponding binders. -/
inductive Labels (f : Nat → α) : Term → Term → Prop where
  | var : f i = f j → Labels f (.var i) (.var j)
  | lam : SameUses a b → Labels f a b → Labels f (.lam a) (.lam b)
  | app : Labels f a b → Labels f c d → Labels f (.app a c) (.app b d)

/-- The free slots of each whole state have exact occurrence lists.
Thus a free leaf cannot be mistaken for a bound one. -/
def View (f : Nat → α) (a b : Term) : Prop :=
  Labels f a b ∧ ∀ i, Uses i a = Uses i b

theorem View.refl (f : Nat → α) (a : Term) : View f a a := by
  refine ⟨?_,fun _ => rfl⟩
  induction a with
  | var => exact .var rfl
  | app _ _ l r => exact .app l r
  | lam _ h => exact .lam ⟨rfl,fun _ => rfl⟩ h

theorem View.lam (h : View f a b) : View f (.lam a) (.lam b) := by
  refine ⟨.lam ⟨congrArg List.length (h.2 0),fun _ => h.2 0⟩ h.1,?_⟩
  intro i
  rw [Uses,Uses,h.2]

theorem View.app (h : View f a b) (k : View f c d) : View f (.app a c) (.app b d) := by
  refine ⟨.app h.1 k.1,?_⟩
  intro i
  rw [Uses,Uses,h.2,k.2]

theorem View.eq (h : View f a b) (inj : ∀ ⦃i j⦄, f i = f j → i = j) : a = b := by
  obtain ⟨q,other⟩ := h
  clear other
  induction q with
  | var e => exact congrArg Term.var (inj e)
  | lam _ _ ih => exact congrArg Term.lam ih
  | app _ _ i j => rw [i,j]

/-- Only the two single-use links move. No additional binder or free
slot changes its use. -/
theorem View.swapped (lt : i < j) (e : f i = f j) :
    View f (wrap (j+1) (.app (.var i) (.var j))) (wrap (j+1) (.app (.var j) (.var i))) := by
  let u : Term := .app (.var i) (.var j)
  let v : Term := .app (.var j) (.var i)
  have counts : ∀ d k, (Uses d (wrap k u)).length = (Uses d (wrap k v)).length ∧
      (Uses d (wrap k u)).length ≤ 1 := by
    intro d k
    induction k generalizing d with
    | zero =>
      by_cases hi : d = i <;> by_cases hj : d = j
      · omega
      all_goals simp [u,v,wrap,Uses,hi,hj] <;> omega
    | succ k ih => simpa only [wrap,Uses,List.length_map] using ih (d+1)
  have labels (k : Nat) : Labels f (wrap k u) (wrap k v) := by
    induction k with
    | zero => exact .app (.var e) (.var e.symm)
    | succ k ih =>
      obtain ⟨h,l⟩ := counts 0 k
      exact .lam ⟨h,by omega⟩ ih
  refine ⟨labels _,?_⟩
  have noFree : ∀ d k, j < d+k →
      Uses d (wrap k u) = [] ∧ Uses d (wrap k v) = [] := by
    intro d k hk
    induction k generalizing d with
    | zero => simp [wrap,u,v,Uses,show d ≠ i by omega,show d ≠ j by omega]
    | succ k ih =>
      obtain ⟨l,r⟩ := ih (d+1) (by omega)
      simp [wrap,Uses,l,r]
  intro d
  obtain ⟨l,r⟩ := noFree d (j+1) (by omega)
  exact l.trans r.symm

end FrontierResearch.Binding
