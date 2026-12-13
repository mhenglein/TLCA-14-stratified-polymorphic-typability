import FrontierResearch.UsedForm

namespace FrontierResearch.Used
open Term Hide Switch Relay Redirect

def source (j : Nat) (t : Term) :=
  Term.app (trail (j+1) (.var 0)) (payload t)

def target (j k : Nat) (t : Term) :=
  Term.app (.lam (.app (.app (Prefix.fill 1 (source j t) k) ident)
    (source j t))) (supplier j k)

theorem transfer (le : n ≤ k+1) (j : Nat) (t : Term) :
    Prefix.Step n (j+1) (program j k t) (target j k t) := by
  rw [Prefix.Step,shift,(operands j k t).1.keepRen (by simp)]
  refine .root le ?_ ?_ (.fn (.fn (.here (withTrail (Prefix.extra _ dummy) k))))
  · rw [supplier,arity,(gatherForm j k (d := 1) (z := .var 0) .var Nat.zero_lt_one).2.2]
    omega
  · have a := Prefix.Source.here (y := 1) (ρ := id) (Prefix.extra (j+1) (payload t))
    rw [renId] at a
    exact .arg a

theorem ignored (k : Nat) (t y : Term) : Run (add y (ignore k t) k) t := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [addMore]
    have b := Beta.root (b := (ignore k t).shift) (u := y)
    rw [eraseArgument] at b
    exact (addRun (.one b) y k).trans ih

theorem collect (j k : Nat) :
    Run (trail j (gather j k ident)) (gather 0 k ident) := by
  have along {a b : Term} (r : Run a b) (h : Nat) : Run (trail h a) (trail h b) := by
    induction h generalizing a b with
    | zero => exact r
    | succ h ih => exact ih r.fn
  have useId (i : Nat) : Run (gather i k (.app ident ident)) (gather i k ident) := by
    suffices ∀ a b, Run a b → Run (gather i k a) (gather i k b) from this _ _ (.one .root)
    induction i with
    | zero =>
      intro a b r
      have ig {t u} (x : Run t u) : Run (ignore k t) (ignore k u) := by
        induction k with
        | zero => exact x
        | succ _ ih => exact ih.shifted.lam
      exact (ig r.shifted.shifted.arg.arg.lam).lam
    | succ _ ih => exact fun _ _ h => (ih _ _ h.shifted.arg).lam
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [trail]
    have r := Beta.root (b := gather j k (.app (.var 0) ident.shift)) (u := ident)
    rw [gatherSub,subst,eraseArgument] at r
    exact (along ((Run.one r).trans (useId j)) j).trans ih

theorem deliver (j k : Nat) (u y : Term) :
    Run (.app (add y (.app (trail (j+1) (supplier j k)) u) k) ident) (.app u ident) := by
  have q := Beta.root (b := gather j k (.var 0)) (u := ident)
  rw [gatherSub] at q
  obtain ⟨_,s⟩ := trailStep j q
  have r := (Run.one s).trans (collect j k)
  have b := Beta.root (b := ignore k (.lam (.app (.var 1) (.app (.var 0)
    ident.shift.shift)))) (u := u)
  rw [ignoreSub] at b
  have p := (addRun (r.fn.trans (.one b)) y k).trans (ignored k _ y)
  have l := Run.one (Beta.root (b := .app u.shift (.app (.var 0) ident)) (u := ident))
  rw [subst,eraseArgument] at l
  exact p.fn.trans (l.trans (Run.arg (.one .root)))

/-- The path under the two outer binders and the sealing lambdas
leads to the literal source, including its free slot numbers. -/
theorem release (j k : Nat) (t : Term) :
    ∃ w, Run (target j k t) w ∧ Inside t w := by
  have inner : Inside t (closeSlots t) := by
    unfold closeSlots
    generalize slots t = m
    induction m with
    | zero => exact .here
    | succ _ ih => exact ih.body
  have p := (deliver j k (payload t) (.var 0)).trans (Padding.payloadRun t)
  have first : Run (target j k t)
      ((Term.app (.app (Prefix.fill 1 (source j t) k) ident) (source j t)).subst
        (single (supplier j k))) := .one .root
  rw [subst,subst,Prefix.fillSub,source,subst,trailSub,(payloadForm t).1.keepSub (by simp)] at first
  exact ⟨_,first.trans p.fn,inner.arg.body.body.fn⟩

theorem recover (pos : 1 ≤ n) (le : n ≤ k+1) (h : Typable n (program j k t)) :
    Typable n t := by
  obtain ⟨_,⟨_,s⟩,i⟩ := release j k t
  exact ((Prefix.preserve pos (transfer le j t) h).steps s).inside i

end FrontierResearch.Used
