import FrontierResearch.DifferenceBlock
import FrontierResearch.FirstBlock

namespace FrontierResearch.Difference
open Term Ty Uniform Descent

theorem positive (d : Deriv n Γ (.lam t) a) : 0 < left a := by
  generalize eq : Term.lam t = u at d
  induction d with
  | var | app => cases eq
  | lam => exact Nat.succ_pos _
  | gen _ _ ih => rw [left,leftClose]; exact ih eq
  | @inst _ _ b _ _ _ _ ih => exact Nat.lt_of_lt_of_le (ih eq) (leftOpen b)

theorem size (h : 0 < left a) : left a = left a.input + 1 := by
  induction a with
  | atom | ref => exact (Nat.lt_irrefl _ h).elim
  | arr => rfl
  | all _ ih => exact ih h

def Rigid (n : Nat) (a : Ty) := 0 < left a ∧ Locked n a

theorem Rigid.use (z : Rigid n a) (d : Deriv n Γ (.var i) b)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a) : left b = left a := by
  rw [size (Nat.lt_of_lt_of_le z.1 (grows d e)),sameInput d c e z.2,← size z.1]

/-- Both ends are rigid. At an application their lengths differ
by exactly one, even when the argument occurrence is instantiated. -/
theorem unit (s : Edge i j t) (d : Deriv n Γ t r) (c : Clean (.scope 0) Γ)
    (h : Γ[i]? = some a) (e : Γ[j]? = some b) (p : Rigid n a) (q : Rigid n b) :
    left a = left b + 1 := by
  induction d generalizing i j with
  | var => cases s
  | lam cl _ ih =>
    cases s with | body u => exact ih u (List.forall_mem_cons.mpr ⟨cl,c⟩) h e
  | app f v l r =>
    cases s with
    | here => rw [← p.use f c h,left,q.use v c e]
    | fn u => exact l u c h e
    | arg u => exact r u c h e
  | gen _ _ ih | inst _ _ _ ih => exact ih s c h e

theorem pruneLeft (a : Ty) : left (prune n ρ a) = left a := by
  induction a generalizing ρ with
  | atom => rfl
  | ref i => simp only [prune]; cases ρ i <;> rfl
  | arr _ _ ih _ => rw [prune,left,left,ih]
  | all b ih => rw [prune,left]; split <;> exact ih

/-- The chosen terms need not have the same environment. Their
result types refer to the two assumptions in the proof of the body. -/
def Has (n : Nat) (u : Term) (a : Ty) :=
  ∃ Γ, Clean (.scope 0) Γ ∧ Deriv n Γ u a

theorem Has.pruned (h : Has n u a) : Has n u (prune n some a) := by
  obtain ⟨_,c,d⟩ := h
  obtain ⟨_,v⟩ := normalize d c
  exact ⟨_,pruneClean c,v.forget⟩

theorem Has.step (h : Has n u a) (e : Beta u p v) : Has n v (prune n some a) := by
  obtain ⟨_,c,d⟩ := h
  obtain ⟨_,z⟩ := normalize d c
  exact ⟨_,pruneClean c,z.contract (pruneClean c) e⟩

theorem Has.rigid (h : Has n (first k) a) (le : n ≤ k+1) : Rigid n a := by
  obtain ⟨_,c,d⟩ := h
  exact ⟨positive d,(firstLocked d c le).2⟩

end FrontierResearch.Difference
