import FrontierResearch.ShellProbe

namespace FrontierResearch.Shell
open Term

/-- Apply a list from the left. -/
def run : Term → List Term → Term
  | f, [] => f
  | f, a::as => run (.app f a) as

theorem add (f : Term) (xs ys) :
    run (run f xs) ys = run f (xs ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a as ih => exact ih _

theorem runSub (xs) (f : Term) (σ : Nat → Term) :
    (run f xs).subst σ = run (f.subst σ) (xs.map (fun t => t.subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem headForm (f : Final t) (z : arity t = 0) :
    ∃ i xs, t = run (.var i) xs := by
  induction t with
  | var i => exact ⟨i,[],rfl⟩
  | lam => cases z
  | app a b ih _ =>
    obtain ⟨i,xs,rfl⟩ := ih (fun _ _ p => f (.fn p)) (noHeadLambda f)
    exact ⟨i,xs++[b],add _ xs [b]⟩

theorem runFeed (f : Feed i j t) (xs) : Feed i (j+xs.length) (run t xs) := by
  induction xs generalizing t j with
  | nil => exact f
  | cons _ _ ih =>
    rw [List.length_cons,show j+(_+1) = j+1+_ from (Nat.succ_add ..).symm]
    exact ih f.push

theorem along (p : Step c r t u) (xs) : Step c r (run t xs) (run u xs) := by
  induction xs generalizing t u with
  | nil => exact p
  | cons _ _ ih => exact ih p.left

theorem transport (ok : Admits (m+2) c r) (path : Path c r t u)
    (h : Reads m (run (t.subst σ) xs)) : Reads m (run (u.subst σ) xs) := by
  induction path with
  | here => exact h
  | next p _ ih => exact ih (preserve ok h (along (p.map _) xs))

theorem peel (ok : Admits (m+2) c r)
    (h : Reads m (run (.lam t) (a :: xs))) :
    Reads m (run (t.subst (single a)) xs) :=
  preserve ok h (along (.inl .beta) xs)

theorem keepsLams (t : Term) (σ : Nat → Term) : arity t ≤ arity (t.subst σ) := by
  induction t generalizing σ with
  | var | app => exact Nat.zero_le _
  | lam _ ih => exact Nat.succ_le_succ (ih _)

theorem enough (ok : Admits (m+2) c r) (h : Reads m (run t xs)) :
    arity t ≤ xs.length := by
  induction xs generalizing t with
  | nil => exact Nat.le_of_eq (within h)
  | cons a xs ih =>
    cases t with
    | var | app => exact Nat.zero_le _
    | lam b => exact Nat.succ_le_succ (Nat.le_trans (keepsLams b _) (ih (peel ok h)))

theorem noExtra (f : Feed m m v) (d : Reads m (run v xs)) : xs = [] := by
  have e := count d (runFeed f xs)
  exact List.eq_nil_of_length_eq_zero (by omega)

end FrontierResearch.Shell
