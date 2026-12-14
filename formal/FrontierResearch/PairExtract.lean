import FrontierResearch.PairRow

namespace FrontierResearch.Pair
open Term Ty Word Difference Switch Hide ManyCalls

/-- The active application supplies the receiver. Its input can be
reconstructed with either of the two closed arguments. -/
theorem common (l : n ≤ k+1) (a : Scoped 0 u) (b : Scoped 0 v)
    (c : Clean (.scope 0) Γ) (q : Γ[1]? = some t) (s : Deriv n Γ (first k) t)
    (d : Reduced n Γ (.app (.app (.var 0) (.app (.var 1) u)) (read m k (.var 1) v)) r y) :
    Uniform.Joint n (probe m k) u v := by
  obtain ⟨_,_,_,_,w,_,_,_⟩ := d.decompose
  cases w with
  | app f g =>
    have lock := (firstLocked s c l).2
    obtain ⟨_,_,_,z⟩ := appParts f.forget
    obtain ⟨_,_,p,x⟩ := appParts z
    obtain ⟨A,_,head,h⟩ := factor g c
    have other : Deriv n Γ (trail k (.app (.var 1) u)) A := by
      apply changeHead k head
      intro _ j
      refine Column.changeApp j (fun _ i => i) ?_
      intro e r fn _
      have eq : e = t.input := sameInput fn c q lock
      rw [← sameInput p c q lock] at eq
      exact .app fn (eq.symm ▸ x)
    have j : Uniform.Joint n (probe m k)
        (trail k (.app (first k) u)) (trail k (.app (first k) v)) :=
      ⟨_,_,_,c,h,putSelector k c q s a other,putSelector k c q s b head⟩
    obtain ⟨_,left⟩ := trailStep k (Beta.root (b := delay 0 k) (u := u))
    obtain ⟨_,right⟩ := trailStep k (Beta.root (b := delay 0 k) (u := v))
    exact Uniform.Joint.feed (i := 0) (k := k) (σ := single u) (τ := single v)
      (j.both left right)

theorem recover (l : n ≤ k+1) (a : Scoped 0 u) (b : Scoped 0 v)
    (d : Typable n (test m k u v)) : Uniform.Joint n (probe m k) u v := by
  obtain ⟨_,_,c,r⟩ := d
  obtain ⟨_,_,f,p⟩ := appParts r
  obtain ⟨_,x⟩ := normalize f c
  obtain ⟨_,z⟩ := normalize p c
  obtain ⟨_,e⟩ := Relay.bodyAt x
  obtain ⟨_,_,_,_,w,_,_,_⟩ := e.decompose
  cases w with
  | lam cl _ r =>
    have cg := pruneClean (n := n) c
    have g := List.forall_mem_cons.mpr ⟨z.forget.closed cg,cg⟩
    exact common l a b (List.forall_mem_cons.mpr ⟨cl,g⟩) rfl
      (ManyCalls.lift (ManyCalls.lift z.forget cg _) g _) r

theorem necessary (l : n ≤ k+1) (a : Fits m g) (b : Fits m h)
    (d : Typable n (test m k (table m g) (table m h))) : Balanced (g ++ h) := by
  obtain ⟨_,_,_,c,f,u,v⟩ := recover l (tableForm a).1 (tableForm b).1 d
  obtain ⟨ht,p⟩ := row l c f
  refine ⟨ht,fun e w => ?_⟩
  exact (List.mem_append.mp w).elim (p g a u e) (p h b v e)

end FrontierResearch.Pair
