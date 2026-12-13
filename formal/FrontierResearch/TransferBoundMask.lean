import FrontierResearch.TransferBoundSafe

namespace FrontierResearch.TransferBound
open Term Ty Prefix Blot Only Hide Switch

/-- Insert (λ_.s) I under m initial lambdas. Reduction restores s
and the reverse direction holds in every context, even at zero. -/
theorem mask (n : Nat) (l : m ≤ arity s) :
    ∃ w, arity w = m ∧ ∀ ρ, SameAt n (w.ren ρ) (s.ren ρ) := by
  induction m generalizing s with
  | zero =>
    refine ⟨.app s.discard ident,rfl,fun ρ => ?_⟩
    have e : s.shift.ren (liftIndex ρ) = (s.ren ρ).shift := by
      unfold shift; rw [renComp,renComp]; rfl
    rw [ren,Term.discard,ren,e]
    exact Padding.remove n _
  | succ m ih =>
    cases s with
    | var | app => exact (Nat.not_succ_le_zero _ l).elim
    | lam t =>
      obtain ⟨w,e,h⟩ := ih (s := t) (Nat.le_of_succ_le_succ l)
      exact ⟨.lam w,by rw [arity,e],fun ρ => (h (liftIndex ρ)).lam⟩

/-- A single root failure also covers fewer holes or leading lambdas. -/
theorem reject (pos : 1 ≤ n) (short : k ≤ r) (l : m ≤ arity s) (c : Scoped 0 s)
    (a : Source j 1 0 id (t.ren (liftIndex Nat.succ)) v)
    (b : Target j r 0 1 v (t.ren (liftIndex Nat.succ)) u)
    (p : Typable n (.app (.lam t) s)) (q : ¬ Typable n (.app (.lam u) s)) :
    ¬ Safe n j k m := by
  intro h
  obtain ⟨w,e,z⟩ := mask n l
  have f := z id
  rw [renId,renId] at f
  have g := z Nat.succ
  rw [c.keepRen (by simp)] at g
  have d : Typable n (.app (.lam t) w) := ((SameAt.refl _).app f .hole).mpr p
  obtain ⟨_,tgt,thinBody⟩ := shorten b short
  refine q (thin pos (((SameAt.refl _).app g .hole).mp (h ?_ d)) (.app (.lam thinBody) (.refl _)))
  rw [shift,ren,ren]
  exact .root ((arityRen _ _).trans e) a tgt

theorem padTerm (d : Deriv n [] t a) (j : Nat) : Deriv n [] (Used.ignore j t) (pad j a) := by
  induction j with
  | zero => exact d
  | succ _ ih => exact Computed.wrapType ih

theorem ignoreArity (j : Nat) (t : Term) : arity (Used.ignore j t) = j + arity t := by
  induction j with
  | zero => simp [Used.ignore]
  | succ j ih =>
    rw [Used.ignore,Term.discard,arity,shift,arityRen,ih]; omega

theorem ignoreScope (j : Nat) (c : Scoped d t) : Scoped d (Used.ignore j t) := by
  induction j with
  | zero => exact c
  | succ _ ih => exact ih.ren (ρ := Nat.succ) (fun _ e => Nat.succ_lt_succ e)

theorem join (pos : 1 ≤ n) (d : Deriv n [] s p)
    (l : Deriv n [p,bottom] u a) (r : Deriv n [p,bottom] v b) :
    Typable n (.app (.lam (.app (.app (.var 1) u) v)) s) := by
  have cp := d.closed (by simp [Clean])
  have cb : Closed bottom := Nat.zero_lt_one
  have c : Clean (.scope 0) [p,bottom] := by simp [Clean,cp,cb]
  have f : Deriv n [p,bottom] (.var 1) (.arr a (.arr b bottom)) :=
    fromLeaf (.var rfl) pos ⟨l.closed c,r.closed c,cb⟩
  exact ⟨[bottom],_,by simp [Clean,cb],.app (.lam cp (.app (.app f l) r)) (weakenClosed d)⟩

theorem db (pos : 2 ≤ n) : Deriv n [] dup (.arr polyId polyId) :=
  .lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    (.app (.inst (b := .arr (.ref 0) (.ref 0)) (u := polyId)
      (.var rfl) pos ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) (.var rfl))

theorem feedRun (j : Nat) (t : Term) : Relay.Run (trail j (Used.ignore j t)) t := by
  have e : ∀ j t, trail j t = Redirect.add ident t j := by
    intro j t
    induction j generalizing t with
    | zero => rfl
    | succ j ih => rw [trail,ih,Redirect.addMore]
  rw [e]
  exact Used.ignored _ _ _

end FrontierResearch.TransferBound
