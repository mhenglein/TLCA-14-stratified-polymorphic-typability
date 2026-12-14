import FrontierResearch.DomainChainSwap
import FrontierResearch.ColumnDomain

namespace FrontierResearch.DomainChain
open Ty Term Uniform Third

def Marked (n x : Nat) (a : Ty) := tip x a ∧ ∀ i, Fixed n i a

theorem Marked.lock (h : Marked n x a) : Locked n a :=
  (zero _).mp (h.2 0)

theorem Marked.next (h : Marked n x a) (p : 0 < left a) :
    Marked n x a.input ∧ depth x a.input + 1 ≤ depth x a := by
  induction a with
  | atom | ref => exact (Nat.lt_irrefl _ p).elim
  | all _ ih => exact ih ⟨h.1,fun i => (h.2 i).1⟩ p
  | arr a b =>
    exact ⟨⟨h.1,fun i => h.2 (i+1)⟩,below (a := a) h.1 b⟩

theorem Marked.call (h : Marked n x a) (d : Deriv n Γ (.var i) (.arr b r))
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a) :
    b = a.input ∧ Marked n x b ∧ depth x b + 1 ≤ depth x a := by
  have q := Descent.fixed h.1 e d
  have u : b = a.input := sameInput d c e h.lock
  exact ⟨u,u.symm ▸ h.next (by rw [← q,left]; omega)⟩

/-- A live generalization at a marked position cannot close a
variable of the first domain, even if it changes the result. -/
theorem Marked.peel (h : Marked n x (.all (a.close y 0))) (c : Closed a)
    (v : live n (a.close y 0)) :
    Marked n x a ∧ (a.close y 0).input = a.input ∧ depth x (a.close y 0) = depth x a := by
  obtain ⟨z,ne⟩ := (tipClose a).mp h.1
  have m := h.lock.2 (of_decide_eq_true v).2
  rw [faceClose,levelClose (faceOk c)] at m
  exact ⟨⟨z,fun i => (closed _).mp (h.2 i).1⟩,inputClose _ (Column.absent m),depthClose _ ne⟩

theorem Marked.binder (h : Marked n x a) (d : Reduced n Γ (.lam u) a q)
    (c : Clean (.scope 0) Γ) :
    ∃ r p, Reduced n (a.input :: Γ) u r p ∧ Closed a.input ∧
      Marked n x a.input ∧ depth x a.input + 1 ≤ depth x a := by
  generalize eq : Term.lam u = v at d
  induction d with
  | var | app => cases eq
  | lam cl _ f =>
    cases eq
    exact ⟨_,_,f,cl,h.next (by rw [left];omega)⟩
  | gen _ v f ih =>
    obtain ⟨b,e,l⟩ := h.peel (f.forget.closed c) v
    rw [input,depth,e,l]
    exact ih b c eq
  | inst f => cases eq; exact (noOpenLambda f).elim

end FrontierResearch.DomainChain
