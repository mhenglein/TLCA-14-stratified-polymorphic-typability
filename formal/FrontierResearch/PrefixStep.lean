import FrontierResearch.PrefixCopy

namespace FrontierResearch.Prefix
open Ty Term

/-- Select the target path in the unchanged body. A prefix of j+1+k
inputs becomes the lifted copy followed by k free holes. -/
inductive Target (j k : Nat) : Nat → Nat → Term → Term → Term → Prop where
  | here : Redirect.Call i (j+k) t → Target j k i y v t (fill y v k)
  | fn : Target j k i y v t r → Target j k i y v (.app t u) (.app r u)
  | arg : Target j k i y v t r → Target j k i y v (.app u t) (.app u r)
  | body : Target j k (i+1) (y+1) v.shift t r → Target j k i y v (.lam t) (.lam r)

open Redirect in
theorem placeWith (spare : Nat) (small : spare ≤ 1) (s : Target j k i y v t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Offer n j Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ k+1+spare) (l : j+1+k+spare ≤ p.rightLen) : Deriv n Γ u r := by
  induction s generalizing Γ r q with
  | here b =>
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    obtain ⟨_,h,_,eq⟩ := completeWith spare small b core c e m a z pos (d := 0) (by omega) (by omega)
    cases eq
    exact finish g (replay o h)
  | fn _ ih =>
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app f b => exact finish g (replay o (.app (ih f c e a z) b.forget))
  | arg _ ih =>
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app f b => exact finish g (replay o (.app f.forget (ih b c e a z)))
  | body _ ih =>
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | lam b _ f =>
      obtain ⟨_,o',h⟩ := a
      exact finish g (replay o (.lam b
        (ih f (by simp [Clean,b]; exact c) e ⟨_,o',h.shift c⟩ z)))

open Redirect in
theorem place (s : Target j k i y v t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Offer n j Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ k+1) (l : j+1+k ≤ p.rightLen) : Deriv n Γ u r :=
  placeWith 0 (by decide) s w c e m a z pos le l

/-- With one spare leading lambda the level budget increases by
one while the target keeps exactly the same number of places. -/
inductive MoveWith (spare : Nat) (n j : Nat) : Nat → Term → Term → Prop where
  | root : n ≤ k+1+spare → j+1+k+spare ≤ arity s →
      Source j (y+1) 0 id t v → Target j k 0 (y+1) v t u →
      MoveWith spare n j y (.app (.lam t) s) (.app (.lam u) s)
  | fn : MoveWith spare n j y t r → MoveWith spare n j y (.app t u) (.app r u)
  | arg : MoveWith spare n j y t r → MoveWith spare n j y (.app u t) (.app u r)
  | body : MoveWith spare n j (y+1) t r → MoveWith spare n j y (.lam t) (.lam r)

abbrev Move := MoveWith 0

namespace Move
export MoveWith (root fn arg body)
end Move

theorem rootWith (spare : Nat) (small : spare ≤ 1) (le : n ≤ k+1+spare) (ar : j+1+k+spare ≤ arity s)
    (take : Source j (y+1) 0 id t v) (put : Target j k 0 (y+1) v t u)
    (f : Reduced n Γ (.lam t) (.arr a r) q)
    (b : Reduced n Γ s a z) (c : Clean (.scope 0) Γ) (h : Γ[y]? = some bottom)
    (pos : 1 ≤ n) : Deriv n Γ (.app (.lam u) s) r := by
  obtain ⟨_,_,_,_,d,o,g,_⟩ := f.decompose
  cases d with
  | lam ca ma body =>
    cases o
    cases g
    have cg : Clean (.scope 0) (a :: Γ) := by simp [Clean,ca]; exact c
    have src := collect take body cg rfl pos (Δ := a :: Γ) h (fun _ _ e => .inl e)
    exact .app (.lam ca
      (placeWith spare small put body cg rfl ma src h pos le (Nat.le_trans ar (Tail.arityLE b)))) b.forget

theorem root (le : n ≤ k+1) (ar : j+1+k ≤ arity s)
    (take : Source j (y+1) 0 id t v) (put : Target j k 0 (y+1) v t u)
    (f : Reduced n Γ (.lam t) (.arr a r) q)
    (b : Reduced n Γ s a z) (c : Clean (.scope 0) Γ) (h : Γ[y]? = some bottom)
    (pos : 1 ≤ n) : Deriv n Γ (.app (.lam u) s) r :=
  rootWith 0 (by decide) le ar take put f b c h pos

theorem keepWith (spare : Nat) (small : spare ≤ 1) (s : MoveWith spare n j y t u) (w : Reduced n Γ t r q)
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
    | root le ar take put => exact rootWith spare small le ar take put f b c z pos
  | gen fresh _ _ ih => exact .gen fresh (ih s c z)
  | inst _ l cu _ ih => exact .inst (ih s c z) l cu

theorem keep (s : Move n j y t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (z : Γ[y]? = some bottom) (pos : 1 ≤ n) :
    Deriv n Γ u r :=
  keepWith 0 (by decide) s w c z pos

/-- The index j counts the copied inputs after the first one. -/
def Step (n j : Nat) (t u : Term) := Move n j 0 t.shift u

theorem preserveWith (spare : Nat) (small : spare ≤ 1) (pos : 1 ≤ n) (s : MoveWith spare n j 0 t.shift u)
    (h : Typable n t) : Typable n u := by
  obtain ⟨Γ,_,c,d⟩ := h
  have cl : Clean (.scope 0) (bottom :: Γ) := by
    have b : Closed bottom := Nat.zero_lt_one
    simp [Clean,b]; exact c
  obtain ⟨_,w⟩ := normalize (d.shift c) cl
  have z : (pruneEnv n (bottom :: Γ))[0]? = some bottom := by
    simp [pruneEnv,bottom,prune,live,level,pos,SlotVal,liftSlots]
  exact ⟨_,_,pruneClean cl,keepWith spare small s w (pruneClean cl) z pos⟩

theorem preserve (pos : 1 ≤ n) (s : Step n j t u) (h : Typable n t) : Typable n u :=
  preserveWith 0 (by decide) pos s h

end FrontierResearch.Prefix
