import FrontierResearch.TailDemandWitness

namespace FrontierResearch.TailDemand
open Term Ty Shell Span Overlap

/-- The common opening is made before inverting each of the
two lambdas. The final terms then have literally the same type. -/
theorem underBoth (v : Reduced n Γ (delay i j) b p)
    (w : Reduced n [] (hold (j+d) (first k)) b q) (g : Clean (.scope 0) Γ)
    (e : TrimEnv n Γ) (z : Γ[i]? = some a) (l : n ≤ d+1) (h : d+1 ≤ a.rightLen) :
    (witness n k a).hit d := by
  induction j generalizing Γ i b p q with
  | zero =>
    rw [Nat.zero_add] at w
    have r := e a (List.mem_of_getElem? z)
    obtain ⟨_,u⟩ := stable g e (v.trim e) (lift (k := k) (d := d) w.forget Γ)
    obtain ⟨_,x⟩ := stable g e r (recover l h g z r v u)
    exact clear x
  | succ j ih =>
    obtain ⟨r,t,o,_⟩ := Fixed.restore Γ (v.trim e) (v.forget.closed g)
    obtain ⟨_,a₁⟩ := Tail.openAll o g v
    obtain ⟨_,a₂⟩ := Tail.openAll o (by simp [Clean]) w
    have ar := Tail.arityLE a₁
    rw [delay,arity] at ar
    rw [Nat.succ_add,hold,Term.discard] at a₂
    cases r with
    | atom | ref => simp [rightLen] at ar
    | all => cases t
    | arr x y =>
      have ce := (a₁.forget.closed g).1
      have tr := (a₁.trim e).1
      obtain ⟨_,b₁⟩ := Relay.bodyAt a₁
      obtain ⟨_,b₂⟩ := Relay.bodyAt a₂
      exact ih b₁ (remove b₂) (List.forall_mem_cons.mpr ⟨ce,g⟩)
        (List.forall_mem_cons.mpr ⟨tr,e⟩) (i := i+1) z

theorem edit (i j k d) :
    Opaque.SomeUses i (hold d (first k)) (delay i j) (hold (j+d) (first k)) := by
  induction j generalizing i with
  | zero => rw [Nat.zero_add]; exact .hit
  | succ j ih =>
    rw [Nat.succ_add,hold,Term.discard,delay]
    apply Opaque.SomeUses.under
    rw [Tree.holdClosed,Tree.holdClosed]
    exact ih _

/-- Being able to place a projection at the arrow forces the
additional comparison, even when the actual operator is computed. -/
theorem sendInput (p : (witness n k (.arr a b)).hit 0)
    (t : Trim n (.arr a b)) (h : n ≤ a.rightLen) :
    Link n (witness n k a) ((witness n k (.arr a b)).drop (k+1)) := by
  change Deriv n [] (first k) (.arr a b) at p
  have c := p.closed (by simp [Clean])
  have z := exposedFirst (.refl _) (by simp [Clean]) p h
  obtain ⟨_,u⟩ := stable (by simp [Clean]) (by simp [TrimEnv]) t p
  obtain ⟨_,v⟩ := Relay.bodyAt u
  have g : Clean (.scope 0) [a] := List.forall_mem_cons.mpr ⟨c.1,by simp⟩
  refine ⟨?_,?_,?_⟩
  · change a.rightLen = b.rightLen + 1 - (k+1)
    omega
  · intro i d
    change Deriv n [] (hold (k+1+i) (first k)) (.arr a b)
    rw [Nat.succ_add,hold,Term.discard,Tree.holdClosed]
    exact .lam c.1 (Overlap.replace (edit 0 k k i) v.forget rfl (lift d [a]) g)
  · intro i l d
    change Deriv n [] (hold (k+1+i) (first k)) (.arr a b) at d
    have size := Grow.exposed (.refl _) d (by simp [Clean])
    rw [arityHeld,rightLen] at size
    rw [Nat.succ_add,hold,Term.discard] at d
    obtain ⟨_,j⟩ := stable (by simp [Clean]) (by simp [TrimEnv]) t d
    obtain ⟨_,m⟩ := Relay.bodyAt j
    exact underBoth v (remove m) g (List.forall_mem_cons.mpr ⟨t.1,by simp⟩)
      rfl l (by omega)

end FrontierResearch.TailDemand
