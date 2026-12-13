import FrontierResearch.HiddenRuns
import FrontierResearch.FirstBlock

namespace FrontierResearch.Hide
open Term

theorem normalAt (ft : Final t) (c : Scoped i t) : Normal i t := by
  induction t generalizing i with
  | var => exact .head (.var c)
  | lam _ ih => exact .lam (ih (fun _ _ s => ft (.body s)) c)
  | app f a l r =>
    have nf := l (fun _ _ s => ft (.fn s)) c.1
    have na := r (fun _ _ s => ft (.arg s)) c.2
    cases nf with
    | head u => exact .head (.app u na)
    | lam _ => exact (ft .root).elim

/-- Both immediate subterms are normal. Thus independent tests on
them, or on any proper subterm, cannot reject at a positive order. -/
theorem sides (e : hide k t = .app f a) :
    Final f ∧ Final a ∧ Typable 1 f ∧ Typable 1 a := by
  have h := oneRedex k t
  have c := closed k t
  rw [e] at h c
  have l : Final f := by intro _ _ s; cases (h.2 (.fn s)).1
  have r : Final a := by intro _ _ s; cases (h.2 (.arg s)).1
  exact ⟨l,r,normalOne (normalAt l c.1),normalOne (normalAt r c.2)⟩

/-- This class mentions only syntax and ordinary strong beta
reduction. Both maximal lengths must occur. -/
def Short (k : Nat) (r : Term) :=
  Scoped 0 r ∧ (∃ u, OnlyRoot r u) ∧
  ¬ Diverges r ∧ Steps (k+4) r ident ∧ Steps (k+5) r ident ∧
  ∀ j u, Steps j r u → j ≤ k+5 ∧ (Final u → u = ident ∧ (j = k+4 ∨ j = k+5))

theorem short (k : Nat) (t : Term) : Short k (hide k t) :=
  ⟨closed k t,⟨_,oneRedex k t⟩,terminates k t,
    (lengths k t).1,(lengths k t).2,fun _ _ s => limits s⟩

/-- One fixed untyped construction copies the entire spectrum
from 2 to k+1, and succeeds unconditionally above it. -/
theorem spectrum (k : Nat) (t : Term) :
    Short k (hide k t) ∧ (∀ j u, Steps (j+1) (hide k t) u → Typable 1 u) ∧
    ∀ n, 2 ≤ n → (Typable n (hide k t) ↔ Typable n t ∨ k+2 ≤ n) :=
  ⟨short k t,fun _ _ s => allLater s,fun _ pos => exactBox pos k t⟩

/-- Any operational test exact even on these short computations
would suffice on arbitrary terms by precomposing with hide. -/
theorem transfer (pos : 2 ≤ n) (p : Term → Prop)
    (test : ∀ r, Short (n-1) r → (p r ↔ Typable n r)) (t : Term) :
    p (hide (n-1) t) ↔ Typable n t := by
  rw [test _ (short _ _),exactBox pos,or_iff_left (by omega)]

theorem noLoop (n : Nat) : ¬ Typable n (.app dup dup) := by
  rintro ⟨Γ,_,c,d⟩
  obtain ⟨_,_,f,v⟩ := appParts d
  obtain ⟨_,s⟩ := normalize f c
  obtain ⟨_,r⟩ := normalize v c
  obtain ⟨_,b⟩ := Relay.bodyAt s
  obtain ⟨_,_,_,_,h,z,_⟩ := Descent.start r (Descent.change .here b rfl)
  exact Nat.lt_irrefl _ (Descent.shorter .here h.forget rfl rfl z)

/-- At the same k, the traces have the same possible lengths and
answer for I and a divergent input. The answers at n may differ. -/
theorem controls (pos : 2 ≤ n) (k : Nat) :
    Typable n (hide k ident) ∧ (Typable n (hide k (.app dup dup)) ↔ k+2 ≤ n) := by
  have i : Typable n ident := ⟨[],_,by simp [Clean],identityType n⟩
  exact ⟨shareBox pos k i,by rw [exactBox pos,or_iff_right (noLoop n)]⟩

end FrontierResearch.Hide
