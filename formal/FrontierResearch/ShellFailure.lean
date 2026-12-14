import FrontierResearch.ShellCover

namespace FrontierResearch.Shell
open Term Ty

/-- A delayed variable cannot lose any of its assumption's arrows. -/
theorem arrowBound (d : Deriv n Γ t b) (h : Delay i j t) (e : Γ[i]? = some a) :
    a.arrows ≤ b.arrows := by
  induction d generalizing i j with
  | var v =>
    cases h
    rw [v] at e
    cases e
    exact Nat.le_refl _
  | app => cases h
  | lam _ _ ih =>
    cases h with
    | later u =>
      have z := ih u (by exact e)
      rw [Ty.arrows]
      omega
  | gen _ _ ih =>
    rw [Ty.arrows,(closeCount _).1]
    exact ih h e
  | @inst _ _ b u _ _ _ ih => exact Nat.le_trans (ih h e) (openCount (u := u) (d := 0) b)

/-- The first domain of a locked assumption is strictly smaller
than the type of any delayed use of the same variable. -/
theorem clash (d : Deriv n Γ (inside j) b) (e : Γ[0]? = some a)
    (c : Clean (.scope 0) Γ) : ¬ Locked n a := by
  intro l
  obtain ⟨u,v,f,w⟩ := appParts d
  have g := (lockedUse f c e l).2.1
  have q := arrowBound w (delaySpec _ _) e
  have p := width_le a
  change u.arrows + 1 = a.width at g
  omega

theorem demand (h : Deriv n Γ (receiver j) b) (c : Clean (.scope 0) Γ) :
    Demands n b := by
  generalize eq : receiver j = t at h
  induction h with
  | var | app => cases eq
  | lam cl sub =>
    cases eq
    exact clash sub rfl (by simp [Clean,cl]; exact c)
  | gen _ _ ih => exact (ih c eq).close
  | @inst _ _ b _ _ _ cl ih => exact Demands.openAt (t := b) (ih c eq) cl

theorem failure (le : n ≤ k+1) (j) : ¬ Typable n (challenge j k) := by
  rintro ⟨Γ,_,c,h⟩
  obtain ⟨_,_,f,u⟩ := appParts h
  exact demand f c (firstLocked u c le).2

theorem closed (j k : Nat) : Scoped 0 (challenge j k) :=
  ⟨⟨Nat.zero_lt_one,Silent.firstScoped j⟩,Silent.firstScoped k⟩

theorem only (j k : Nat) :
    OnlyRoot (challenge j k) (.app (first k) (hold j (first k))) := by
  have p := onlyBeta (Final.var.app (delayFinal 0 j) (f := .var 0) rfl) (Silent.firstFinal k)
  rw [subst,held] at p
  exact p

end FrontierResearch.Shell
