import FrontierResearch.ShellSupply

namespace FrontierResearch.Shell
open Term

theorem typableDelay (pos : 1 ≤ n) (i s) : Typable n (delay i s) := by
  induction s generalizing i with
  | zero =>
    exact ⟨leavesEnv (i+1),bottom,leavesClean _,.var (by simp [leavesEnv])⟩
  | succ s ih => exact (abstractBody pos).mpr (ih _)

/-- Every normal reduct of an unused prefix is the source itself. -/
theorem fixedDelay (ok : Admits (m+2) c r) (p : Path c r (delay i s) t)
    (z : Final t) : t = delay i s := by
  obtain ⟨v,f,g⟩ := signal m
  apply force ok f z
  intro b
  let σ := fun j => if j = i then v else first b
  have e : σ i = v := if_pos rfl
  have q : b ≤ arity (first b) := by rw [Redirect.arityFirst]; omega
  refine ⟨σ,first b,e,fun j ne => ?_,q,transport ok p ?_⟩
  · simpa only [σ,if_neg ne] using q
  · rw [held,e]
    exact lone g _ _

/-- The erasing probe determines the head and the number of arguments. -/
theorem fixedHead (ok : Admits (m+2) c r) (ne : i ≠ j)
    (p : Path c r (.app (.var i) (delay j s)) t) (z : Final t) :
    ∃ w, t = .app (.var i) w ∧ Final w := by
  obtain ⟨v,f,g⟩ := signal m
  apply operator ok f z
  intro b
  let σ := fun l => if l = i then v.discard else first b
  refine ⟨σ,if_pos rfl,?_,?_⟩
  · intro l e
    simp [σ,e,Redirect.arityFirst]
  · have h : Reads m (run ((Term.app (.var i) (delay j s)).subst σ) []) := by
      change Reads m ((Term.app (.var i) (delay j s)).subst σ)
      rw [subst,subst,held]
      simpa only [σ,if_pos rfl,if_neg (Ne.symm ne)] using ignore g s b
    exact transport ok p h

/-- The projection probe then determines the entire remaining argument.
Its length b is arbitrary, so even a second use of the head is tested. -/
theorem fixedCall (ok : Admits (m+2) c r) (ne : i ≠ j)
    (p : Path c r (.app (.var i) (delay j s)) t) (z : Final t) :
    t = .app (.var i) (delay j s) := by
  obtain ⟨w,rfl,d⟩ := fixedHead ok ne p z
  obtain ⟨v,f,g⟩ := signal m
  apply congrArg (app (.var i))
  apply force ok f d
  intro b
  let σ := fun l => if l = j then v else first b
  have a : σ i = first b := if_neg ne
  have e : σ j = v := if_pos rfl
  have q : b ≤ arity (first b) := by rw [Redirect.arityFirst]; omega
  refine ⟨σ,first b,e,fun l h => ?_,q,?_⟩
  · simpa only [σ,if_neg h] using q
  · let xs := List.replicate b (first b) ++ List.replicate s (first b)
    have h : Reads m (run ((Term.app (.var i) (delay j s)).subst σ) xs) := by
      rw [subst,subst,held,a,e]
      exact choose g s b
    have y := transport ok p h
    rw [subst,subst,a] at y
    exact takeArg ok y

theorem noDelay (ok : Admits (m+2) c r) (i s) : Quiet c r (delay i s) := by
  obtain ⟨v,p,q⟩ := finish (ok.stops (typableDelay (by omega) i s))
  rwa [← fixedDelay ok p q.final]

theorem noCall (ok : Admits (m+2) c r) (ne : i ≠ j) (s) :
    Quiet c r (.app (.var i) (delay j s)) := by
  have l := (freeCall (n := m+2) (by omega) i).mpr (typableDelay (by omega) j s)
  obtain ⟨v,p,q⟩ := finish (ok.stops l)
  rwa [← fixedCall ok ne p q.final]

end FrontierResearch.Shell
