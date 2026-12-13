import FrontierResearch.ThirdLeft

namespace FrontierResearch.Descent
open Ty Term Uniform Relay Third

/-- Start at slot i in a body. A use as function costs one. Entering
a lambda supplied as its first argument costs two and changes the slot.
Other syntax only locates the chosen occurrence, including under binders. -/
inductive Follow : Nat → Nat → Term → Prop where
  | stop : Follow i 0 t
  | call : Follow i 1 (.app (.var i) u)
  | enter : Follow 0 j u → Follow i (j+2) (.app (.var i) (.lam u))
  | fn : Follow i j t → Follow i j (.app t u)
  | arg : Follow i j u → Follow i j (.app t u)
  | body : Follow (i+1) j u → Follow i j (.lam u)

theorem openTip (t : tip x a) : left (openAt u d a) = left a := by
  induction a generalizing d with
  | atom => rfl
  | ref => contradiction
  | all _ ih => exact ih t
  | arr _ _ ih _ => exact congrArg Nat.succ (ih t)

/-- The context protects the terminal name even at a use of a
polymorphic assumption. -/
theorem fixed (t : tip x a) (e : Γ[i]? = some a) (h : Deriv n Γ (.var i) b) :
    left b = left a := by
  generalize eq : Term.var i = v at h
  induction h with
  | var y => cases eq; rw [e] at y; cases y; rfl
  | lam | app => cases eq
  | gen _ _ ih => exact (leftClose _ (d := 0)).trans (ih e eq)
  | @inst _ _ b u d _ _ ih =>
    cases eq
    have td := tipUse d e t
    exact (openTip (a := b) (u := u) (d := 0) td).trans (ih e rfl)

theorem binder (d : Reduced n Γ (.lam u) a q) (t : tip x a) :
    ∃ b r p, Reduced n (b :: Γ) u r p ∧ tip x b ∧ left a = left b + 1 := by
  generalize eq : Term.lam u = v at d
  induction d with
  | var | app => cases eq
  | lam _ _ f => cases eq; exact ⟨_,_,_,f,t,rfl⟩
  | @gen z _ _ a _ _ _ _ ih =>
    obtain ⟨b,r,p,f,g,h⟩ := ih ((tipClose a).mp t).1 eq
    exact ⟨b,r,p,f,g,(leftClose a (x := z) (d := 0)).trans h⟩
  | inst h => cases eq; exact (noOpenLambda h).elim

theorem bound (s : Follow i j v) (d : Reduced n Γ v b q)
    (e : Γ[i]? = some a) (t : tip x a) : j ≤ left a := by
  induction s generalizing Γ b q a with
  | stop => exact Nat.zero_le _
  | call =>
    obtain ⟨_,_,f,_⟩ := appParts d.forget
    rw [← fixed t e f,left]
    omega
  | enter _ ih =>
    obtain ⟨_,_,_,_,h,_,_,_⟩ := d.decompose
    cases h with
    | app f u =>
      have tu := tipUse f.forget e t
      obtain ⟨_,_,_,g,r,l⟩ := binder u tu
      have w := ih g rfl r
      rw [← fixed t e f.forget,left,l]
      omega
  | fn _ ih =>
    obtain ⟨_,_,_,_,h,_,_,_⟩ := d.decompose
    cases h with
    | app f _ => exact ih f e t
  | arg _ ih =>
    obtain ⟨_,_,_,_,h,_,_,_⟩ := d.decompose
    cases h with
    | app _ u => exact ih u e t
  | body _ ih =>
    obtain ⟨_,_,_,_,h,_,_,_⟩ := d.decompose
    cases h with
    | lam _ _ u => exact ih u e t

/-- No position holding a self-call can have a fixed first path. -/
theorem change (s : SelfCall i t) (d : Reduced n Γ t b q)
    (e : Γ[i]? = some a) : ¬ Stuck n a := by
  induction d generalizing i with
  | var => cases s
  | lam _ _ _ ih => cases s with | under z => exact ih z e
  | app f v l r =>
    cases s with
    | left z => exact l z e
    | right z => exact r z e
    | here =>
      have h := grows v.forget e
      obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
      cases core with
      | var y =>
        cases g
        rw [e] at y
        cases y
        intro stuck
        have lock := leftFixed stuck o
        rw [left] at lock
        omega
  | gen _ _ _ ih | inst _ _ _ _ ih => exact ih s e

theorem start (v : Reduced n Γ (.lam t) a q) (h : ¬ Stuck n a) :
    ∃ b r p x, Reduced n (b :: Γ) t r p ∧ tip x b ∧ left b + 2 ≤ n := by
  generalize eq : Term.lam t = u at v
  induction v with
  | var | app => cases eq
  | lam c _ f =>
    cases eq
    rcases tipOr c with l | ⟨x,z⟩
    · exact (h (.inr l)).elim
    have lt := Nat.lt_of_not_ge (fun y => h (.inl y))
    rw [left] at lt
    exact ⟨_,_,_,x,f,z,lt⟩
  | gen _ _ _ ih => exact ih (fun z => h (closeStuck z)) eq
  | inst f => cases eq; exact (noOpenLambda f).elim

/-- No normality, closedness, extra identity entry, or restriction on the
surrounding receiver is required. -/
theorem barrier (h : SelfCall 0 m) (s : Follow 0 j t)
    (v : Typable n (.app (.lam m) (.lam t))) : j+2 ≤ n := by
  obtain ⟨Γ,_,c,d⟩ := v
  obtain ⟨_,_,f,u⟩ := appParts d
  obtain ⟨_,p⟩ := normalize f c
  obtain ⟨_,q⟩ := normalize u c
  obtain ⟨_,b⟩ := bodyAt p
  obtain ⟨_,_,_,_,r,z,l⟩ := start q (change h b rfl)
  exact Nat.le_trans (Nat.add_le_add_right (bound s r rfl z) 2) l

theorem observed (s : Steps k t v) (z : Inside (.app (.lam m) (.lam u)) v)
    (h : SelfCall 0 m) (p : Follow 0 j u) (ok : Typable n t) : j+2 ≤ n :=
  barrier h p ((ok.steps s).inside z)

end FrontierResearch.Descent
