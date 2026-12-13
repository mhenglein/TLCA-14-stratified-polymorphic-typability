import FrontierResearch.RedirectCall

namespace FrontierResearch.Redirect
open Ty Term

/-- To take an argument out of a lambda, replace its references to
the lost parameter with y. Keep the other binding links. -/
def drop (y : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => y
  | i+1 => ρ i

inductive Take (y : Nat) : Nat → (Nat → Nat) → Term → Term → Prop where
  | here : Take y i ρ (.app (.var i) u) (u.ren ρ)
  | fn : Take y i ρ t v → Take y i ρ (.app t r) v
  | arg : Take y i ρ t v → Take y i ρ (.app r t) v
  | body : Take y (i+1) (drop y ρ) t v → Take y i ρ (.lam t) v

theorem takeInput (s : Take y i ρ t v) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (pos : 1 ≤ n)
    (z : Δ[y]? = some bottom)
    (map : ∀ j b, Γ[j]? = some b → Δ[ρ j]? = some b ∨ (1 ≤ n ∧ Δ[ρ j]? = some bottom)) :
    Input n Δ p v := by
  induction s generalizing Γ r q with
  | here =>
    obtain ⟨_,_,_,_,core,_,_,_⟩ := w.decompose
    cases core with
    | app f u =>
      obtain ⟨_,d⟩ := lookupArrow f e
      exact ⟨_,_,_,d,u.forget.move c map⟩
  | fn _ ih =>
    obtain ⟨_,_,_,_,core,_,_,_⟩ := w.decompose
    cases core with | app f _ => exact ih f c e map
  | arg _ ih =>
    obtain ⟨_,_,_,_,core,_,_,_⟩ := w.decompose
    cases core with | app _ u => exact ih u c e map
  | body _ ih =>
    obtain ⟨_,_,_,_,core,_,_,_⟩ := w.decompose
    cases core with
    | lam b _ f =>
      refine ih f (by simp [Clean,b]; exact c) e ?_
      intro j a h
      cases j with
      | zero => exact .inr ⟨pos,z⟩
      | succ j => exact map j a h

/-- Replace an entire call, retaining the rest of its context.
Under a lambda, shift the input so the new parameter cannot capture it. -/
inductive Put (k : Nat) : Nat → Nat → Term → Term → Term → Prop where
  | here : Call i k t → Put k i y v t (feed i y v k)
  | fn : Put k i y v t r → Put k i y v (.app t u) (.app r u)
  | arg : Put k i y v t r → Put k i y v (.app u t) (.app u r)
  | body : Put k (i+1) (y+1) (v.shift) t r → Put k i y v (.lam t) (.lam r)

theorem putInput (s : Put k i y v t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Input n Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ k+1) (l : k+1 ≤ p.rightLen) : Deriv n Γ u r := by
  induction s generalizing Γ r q with
  | here b => exact replaceCall b w c e m a z pos le l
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
      obtain ⟨_,_,_,d,h⟩ := a
      exact finish g (replay o (.lam b
        (ih f (by simp [Clean,b]; exact c) e ⟨_,_,_,d,h.shift c⟩ z)))

/-- All indices refer to the input with an extra slot y. Choose both
sites in the original body. The supplier and the binding stay in place. -/
inductive Change (n : Nat) : Nat → Term → Term → Prop where
  | root : n ≤ k+1 → k+1 ≤ arity s → Take (y+1) 0 id t v → Put k 0 (y+1) v t u →
      Change n y (.app (.lam t) s) (.app (.lam u) s)
  | fn : Change n y t r → Change n y (.app t u) (.app r u)
  | arg : Change n y t r → Change n y (.app u t) (.app u r)
  | body : Change n (y+1) t r → Change n y (.lam t) (.lam r)

theorem root (le : n ≤ k+1) (ar : k+1 ≤ arity s) (take : Take (y+1) 0 id t v)
    (put : Put k 0 (y+1) v t u) (f : Reduced n Γ (.lam t) (.arr a r) q)
    (b : Reduced n Γ s a j) (c : Clean (.scope 0) Γ) (z : Γ[y]? = some bottom)
    (pos : 1 ≤ n) : Deriv n Γ (.app (.lam u) s) r := by
  obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
  cases core with
  | lam ca ma body =>
    cases o
    cases g
    have cg : Clean (.scope 0) (a :: Γ) := by simp [Clean,ca]; exact c
    have d := takeInput take body cg rfl pos (Δ := a :: Γ) z (fun _ _ e => .inl e)
    exact .app (.lam ca
      (putInput put body cg rfl ma d z pos le (Nat.le_trans ar (Tail.arityLE b)))) b.forget

theorem keep (s : Change n y t u) (w : Reduced n Γ t r q)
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

def Step (n : Nat) (t u : Term) := Change n 0 t.shift u

theorem redirect (s : Step n t u) (pos : 1 ≤ n) (h : Typable n t) : Typable n u := by
  obtain ⟨Γ,_,c,d⟩ := h
  have cl : Clean (.scope 0) (bottom :: Γ) := by
    have b : Closed bottom := Nat.zero_lt_one
    simp [Clean,b]; exact c
  obtain ⟨_,w⟩ := normalize (d.shift c) cl
  have z : (pruneEnv n (bottom :: Γ))[0]? = some bottom := by
    simp [pruneEnv,bottom,prune,live,level,pos,SlotVal,liftSlots]
  exact ⟨_,_,pruneClean cl,keep s w (pruneClean cl) z pos⟩

end FrontierResearch.Redirect
