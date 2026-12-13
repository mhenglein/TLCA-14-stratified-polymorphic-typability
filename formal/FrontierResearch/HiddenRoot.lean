import FrontierResearch.HiddenLock
import FrontierResearch.ColumnExact

namespace FrontierResearch.Hide
open Term Ty Switch

def activeArm (k : Nat) := Term.app (trail k (.app (first k) dummy)) ident
def after (k : Nat) (t : Term) := (activeArm k).app (.app (first k) (payload t))

theorem flatTrail (k : Nat) (z : arity u = 0) : arity (trail k u) = 0 := by
  induction k generalizing u with
  | zero => exact z
  | succ _ ih => exact ih rfl

theorem normalTrail (k : Nat) (f : Final u) (z : arity u = 0) : Final (trail k u) := by
  induction k generalizing u with
  | zero => exact f
  | succ _ ih => exact ih (f.app (.lam .var) z) rfl

theorem closedTrail (k : Nat) (f : Scoped d u) : Scoped d (trail k u) := by
  induction k generalizing u with
  | zero => exact f
  | succ _ ih => exact ih ⟨f,Nat.zero_lt_succ _⟩

theorem closed (k : Nat) (t : Term) : Scoped 0 (hide k t) := by
  have hv : Scoped 1 dummy := Nat.zero_lt_succ _
  have hu : Scoped 1 (payload t) := (scopedIff _).mpr
    (Nat.le_trans ((scopedIff _).mp (payloadForm t).1) (by decide))
  exact ⟨⟨⟨closedTrail k (u := .app (.var 0) dummy) ⟨Nat.zero_lt_one,hv⟩,
    Nat.zero_lt_succ _⟩,Nat.zero_lt_one,hu⟩,Silent.firstScoped _⟩

theorem oneRedex (k : Nat) (t : Term) : OnlyRoot (hide k t) (after k t) := by
  have s : Final (.app (.var 0) dummy) := Final.var.app (.lam (.lam (.lam .var))) rfl
  have f : Final (body k (payload t) dummy) :=
    ((normalTrail k s rfl).app (.lam .var) (flatTrail _ rfl)).app
      (Final.var.app (payloadForm t).2.1 rfl) rfl
  have h := onlyBeta f (Silent.firstFinal k)
  rw [body,subst,subst,trailSub,subst,subst,subst,(payloadForm t).1.keepSub (by simp)] at h
  exact h

/-- After the root step the two projection occurrences can choose
unrelated domains. Use simple arrows for all the ignored arguments. -/
def pad : Nat → Ty → Ty
  | 0, a => a
  | k+1, a => .arr polyId (pad k a)

theorem padFirst (k : Nat) (c : Closed a) :
    Deriv n [] (first k) (.arr a (pad k a)) := by
  suffices ∀ i Γ, Γ[i]? = some a → Deriv n Γ (delay i k) (pad k a) from .lam c (this 0 _ rfl)
  induction k with
  | zero => exact fun _ _ e => .var e
  | succ _ ih =>
    intro i Γ e
    exact .lam (a := polyId) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩ (ih (i+1) _ e)

theorem padElim (k : Nat) (d : Deriv n [] t (pad k a)) : Deriv n [] (trail k t) a := by
  induction k generalizing t with
  | zero => exact d
  | succ _ ih => exact ih (.app d (identityType n))

theorem cheap (k : Nat) (t : Term) : Typable 1 (after k t) := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨_,a,_,d⟩ := (payloadForm t).2.2
  have u : Deriv 1 [] (payload t) a := by
    simpa using cutEnv d (k := 0) ((scopedIff _).mp (payloadForm t).1)
  have right := Deriv.app (padFirst k (u.closed c)) u
  have v : Deriv 1 [] dummy (.arr polyId (.arr (pad k a) answer)) :=
    .lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
      (.lam (right.closed c) (.lam Nat.zero_lt_one (.var rfl)))
  have left := padElim k (Deriv.app (padFirst k (v.closed c)) v)
  exact ⟨[],_,c,.app (.app left (identityType 1)) right⟩

theorem everyStep (s : Beta (hide k t) p u) : Typable 1 u := by
  obtain ⟨_,rfl⟩ := (oneRedex k t).2 s
  exact cheap k t

theorem allLater (s : Steps (j+1) (hide k t) u) : Typable 1 u := by
  cases s with
  | cons b q => exact (everyStep b).steps q

end FrontierResearch.Hide
