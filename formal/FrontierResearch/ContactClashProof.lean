import FrontierResearch.ContactClash
import FrontierResearch.BatchOmega

namespace FrontierResearch.Contact.Clash

open Ty
open FrontierResearch.Batch.Omega

/- A forced environment records the type-test of every variable which the
   syntax predicate has marked true. -/
def Compatible (e : Nat → Bool) (σ v : Truth) (Γ : List Ty) : Prop :=
  ∀ i a, e i = true → Γ[i]? = some a → test σ v a

theorem compatibleExtendFalse (h : Compatible e σ v Γ) :
    Compatible (extend e false) σ v (a :: Γ) := by
  intro i b hi hb
  cases i with
  | zero =>
    simp [extend] at hi
  | succ i =>
    apply h i b
    · simpa [extend] using hi
    · simpa using hb

theorem compatibleExtendTrue (h : Compatible e σ v Γ) (ha : test σ v a) :
    Compatible (extend e true) σ v (a :: Γ) := by
  intro i b hi hb
  cases i with
  | zero =>
    simp [extend] at hi
    have : b = a := by simpa using hb.symm
    subst b
    exact ha
  | succ i =>
    apply h i b
    · simpa [extend] using hi
    · simpa using hb

theorem compatibleClosed (h : Compatible e σ v Γ) (c : Clean (.scope 0) Γ) :
    Compatible e σ w Γ := by
  intro i a hi ha
  rw [← closed (c a (List.mem_of_getElem? ha))]
  exact h i a hi ha

theorem derivSound (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    ∀ e σ v, Compatible e σ v Γ →
      clash e t = false ∧ (forced e t = true → test σ v a) := by
  induction d with
  | var look =>
    intro e σ v h
    constructor
    · rfl
    · intro force
      exact h _ _ force look
  | @lam A Γ0 body B ca _ ih =>
    intro e σ v h
    have cb : Clean (.scope 0) (A :: Γ0) := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ca
      · exact c b hb
    have ih' := ih cb
    constructor
    · exact ih' (extend e false) σ v
        (compatibleExtendFalse h) |>.1
    · intro force
      change clash (extend e true) _ = true at force
      change ¬ test σ v A
      intro notType
      have no := ih' (extend e true) σ v
        (compatibleExtendTrue h notType) |>.1
      rw [no] at force
      cases force
  | @app Γ0 fn A B arg fnDer argDer ihFn ihArg =>
    intro e σ v h
    have fn' := ihFn c e σ v h
    have arg' := ihArg c e σ v h
    constructor
    · rw [clash, fn'.1, arg'.1]
      cases hf : forced e fn with
      | false => simp
      | true =>
        cases ha : forced e arg with
        | false => simp
        | true =>
          have ftest := fn'.2 (by simp [hf])
          have atest := arg'.2 (by simp [ha])
          have fnot : ¬ test σ v A := by simpa [test] using ftest
          exact (fnot atest).elim
    · simp [forced]
  | @gen x Γ0 u A fresh body ih =>
    intro e σ v h
    have ih' := ih c
    constructor
    · exact ih' e σ v h |>.1
    · intro force
      intro p
      rw [introKey]
      have hp : Compatible e
          (putAt σ x (FrontierResearch.Batch.Omega.extend p v 0))
          (FrontierResearch.Batch.Omega.extend p v) Γ0 := by
        intro i b hi hb
        rw [← introKey (d := 0), noClose (fresh b (List.mem_of_getElem? hb))]
        exact compatibleClosed h c i b hi hb
      exact (ih' e (putAt σ x (FrontierResearch.Batch.Omega.extend p v 0))
        (FrontierResearch.Batch.Omega.extend p v) hp).2 force
  | inst body level cu ih =>
    intro e σ v h
    have ih' := ih c
    constructor
    · exact ih' e σ v h |>.1
    · intro force
      apply specialise (v := v) (σ := σ)
      · intro w
        exact ih' e σ w (compatibleClosed h c) |>.2 force
      · exact cu

theorem sound {n : Nat} {t : Term} (h : reject t = true) : ¬ Typable n t := by
  rintro ⟨Γ, a, c, d⟩
  have q := derivSound d c (fun _ => false) (fun _ => True) (fun _ => True) (by
    intro i b hi hb
    simp at hi)
  rw [reject] at h
  rw [q.1] at h
  cases h

def selfTrap : Term :=
  .lam (.app (.var 0) (.lam (.app (.var 0) (.var 1))))

theorem controls :
    reject (.app dup dup) = true ∧
    reject (.app selfTrap selfTrap) = true ∧
    reject (.app ident ident) = false ∧
    reject (.app ident.discard (.app dup dup)) = true ∧
    reject (.app (.var 0) (.var 0)) = false ∧
    reject (.lam (.lam (.app (.var 0) (.var 0)))) = false := by
  decide

end FrontierResearch.Contact.Clash
