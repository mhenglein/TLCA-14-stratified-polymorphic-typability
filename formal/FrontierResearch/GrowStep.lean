import FrontierResearch.GrowProbe

namespace FrontierResearch.Grow
open Ty Term

/-- The guard is a finite observation, at the same redex as the
transfer. The observed calls need not be among the copied ones. -/
inductive Move (n j : Nat) : Nat → Term → Term → Prop where
  | root : n ≤ k+2 → Bound n s t (j+1+k+1) →
      Prefix.Source j (y+1) 0 id t v → Prefix.Target j k 0 (y+1) v t u →
      Move n j y (.app (.lam t) s) (.app (.lam u) s)
  | fn : Move n j y t r → Move n j y (.app t u) (.app r u)
  | arg : Move n j y t r → Move n j y (.app u t) (.app u r)
  | body : Move n j (y+1) t r → Move n j y (.lam t) (.lam r)

theorem root (le : n ≤ k+2) (ar : Bound n s t (j+1+k+1))
    (take : Prefix.Source j (y+1) 0 id t v) (put : Prefix.Target j k 0 (y+1) v t u)
    (f : Reduced n Γ (.lam t) (.arr a r) q)
    (b : Reduced n Γ s a z) (c : Clean (.scope 0) Γ) (h : Γ[y]? = some bottom)
    (pos : 1 ≤ n) : Deriv n Γ (.app (.lam u) s) r := by
  obtain ⟨_,_,_,_,d,o,g,_⟩ := f.decompose
  cases d with
  | lam ca ma body =>
    cases o
    cases g
    have cg : Clean (.scope 0) (a :: Γ) := by simp [Clean,ca]; exact c
    have src := Prefix.collect take body cg rfl pos (Δ := a :: Γ) h (fun _ _ e => .inl e)
    exact .app (.lam ca
      (Prefix.placeWith 1 (Nat.le_refl _) put body cg rfl ma src h pos le
        (sound ar body b.forget c))) b.forget

theorem keep (s : Move n j y t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (z : Γ[y]? = some bottom) (pos : 1 ≤ n) :
    Deriv n Γ u r := by
  induction w generalizing y u with
  | var => cases s
  | lam ca _ _ ih =>
    cases s with
    | body h => exact .lam ca (ih h (by simp [Clean,ca]; exact c) z)
  | app f b ih jh =>
    cases s with
    | fn h => exact .app (ih h c z) b.forget
    | arg h => exact .app f.forget (jh h c z)
    | root le ar take put => exact root le ar take put f b c z pos
  | gen fresh _ _ ih => exact .gen fresh (ih s c z)
  | inst _ l cu _ ih => exact .inst (ih s c z) l cu

def Step (n j : Nat) (t u : Term) := Move n j 0 t.shift u

theorem preserve (pos : 1 ≤ n) (s : Step n j t u)
    (h : Typable n t) : Typable n u := by
  obtain ⟨Γ,_,c,d⟩ := h
  have cl : Clean (.scope 0) (bottom :: Γ) := by
    have b : Closed bottom := Nat.zero_lt_one
    simp [Clean,b]; exact c
  obtain ⟨_,w⟩ := normalize (d.shift c) cl
  have z : (pruneEnv n (bottom :: Γ))[0]? = some bottom := by
    simp [pruneEnv,bottom,prune,live,level,pos,SlotVal,liftSlots]
  exact ⟨_,_,pruneClean cl,keep s w (pruneClean cl) z pos⟩

end FrontierResearch.Grow
