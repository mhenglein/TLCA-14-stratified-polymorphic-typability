import FrontierResearch.ShellRules

namespace FrontierResearch.Shell
open Term Tail Uniform Switch

/-- Insert a term below a saturated list of binders. The selector context
makes joint use an observable membership question on untyped terms. -/
def Reads (m : Nat) (t : Term) := Joint (m+2) dup ident (.lam (wrap m t))

theorem Step.wrapped (p : Step c r t u) (m : Nat) :
    Step c r (wrap m t) (wrap m u) := by
  induction m with
  | zero => exact p
  | succ _ ih => exact ih.lam

theorem Step.trailing (p : Step c r t u) (j : Nat) :
    Step c r (trail j t) (trail j u) := by
  induction j generalizing t u with
  | zero => exact p
  | succ j ih => exact ih p.left

theorem preserve (ok : Admits (m+2) c r) (d : Reads m t) (p : Step c r t u) :
    Reads m u := by
  have e (v) := criterion (h := dup) (u := ident) (v := v)
    (n := m+2) (k := m+1) (by omega) (by omega)
  apply (e _).mp
  refine ok.forward ((e _).mpr d) ?_
  have a := (p.wrapped m).lam.shifted.shifted
  exact (a.right.trailing (m+1)).right.right.lam.left.right.lam

theorem same (ok : Admits (m+2) c r) (d : Reads m t) (b : Beta t p u) :
    Reads m u := preserve ok d (.beta b)

theorem within (v : Reads m t) : arity t = 0 := by
  have q := arityBound v
  have e (i : Nat) : arity (wrap i t) = arity t + i := by
    induction i with
    | zero => rfl
    | succ _ ih => rw [wrap,arity,ih]; omega
  rw [e] at q
  omega

theorem count (v : Reads m t) (f : Feed m j t) : m = j := by
  have e (k i) (p : Feed (i+k) j t) : ReturnCall i j k (wrap k t) := by
    induction k generalizing i with
    | zero => exact .done p
    | succ k ih => exact .later (ih (i+1) (by rwa [show i+1+k = i+(k+1) by omega]))
  exact HeadBalance.balance (e m 0 (by simpa using f)) v

/-- A derivation at the innermost point can be changed at the same type. -/
def Offers (m : Nat) (t : Term) :=
  ∃ Γ, Clean (.scope 0) Γ ∧ Deriv (m+2) Γ t (.atom 0) ∧
    ∀ u, Deriv (m+2) Γ u (.atom 0) → Reads m u

theorem jointly (d : Deriv (m+2) [] (.lam (wrap m t)) (tower (m+1) (.atom 0))) :
    Reads m t := by
  have c : Closed (.atom 0) := True.intro
  have g : Clean (.scope 0) [] := by simp [Clean]
  let a := Ty.all (tower (m+1) (.ref 0))
  have q {v} (h : Deriv (m+2) [] v (tower (m+1) (.atom 0))) :
      Deriv (m+2) [] v a := by
    simpa [a,towerClose,Ty.close] using Deriv.gen (x := 0) (by simp [Clean]) h
  have i := q (v := ident) (.lam (towerClosed m c) (.var rfl))
  have x : Deriv (m+2) [a] (.var 0) a := .var rfl
  have y (b : Ty) (cb : Closed b) : Deriv (m+2) [a] (.var 0) (tower (m+1) b) := by
    have z : (tower (m+1) (.ref 0)).level 0 ≤ m+2 := by rw [towerLevel]; omega
    simpa [towerOpen,Ty.openAt] using Deriv.inst x z cb
  have f := y (endo (.atom 0)) ⟨c,c⟩
  rw [oneMore] at f
  exact ⟨[],a,_,g,.lam (i.closed g) (.app f (y _ c)),i,q d⟩

theorem signal (m : Nat) : ∃ v, Feed m m v ∧ Offers m v := by
  have ca : Closed (.atom 0) := True.intro
  suffices ∀ j i p Γ t, Feed i p t → Clean (.scope 0) Γ →
      Deriv (m+2) Γ t (tower j (.atom 0)) →
      (∀ u, Deriv (m+2) Γ (wrap j u) (tower j (.atom 0)) → Reads m u) →
      ∃ v, Feed (i+j) (p+j) v ∧ Offers m v by
    simpa using this m 0 0 [tower m (.atom 0)] (.var 0) .start
      (by simp [Clean,towerClosed m ca]) (.var rfl) (fun _ h => jointly (.lam (towerClosed m ca) h))
  intro j
  induction j with
  | zero =>
    intro i p Γ t f h d q
    exact ⟨t,f,Γ,h,d,q⟩
  | succ j ih =>
    intro i p Γ t f h d q
    have z := towerClosed j ca
    have w := ih (i+1) (p+1) (tower j (.atom 0) :: Γ) (.app t.shift (.var 0))
      (.push (f.ren Nat.succ)) (by simp [Clean,z]; exact h)
      (.app (a := tower j (.atom 0)) (d.shift h) (.var rfl)) (fun _ s => q _ (.lam z s))
    rwa [show i+(j+1) = i+1+j by omega,show p+(j+1) = p+1+j by omega]

end FrontierResearch.Shell
