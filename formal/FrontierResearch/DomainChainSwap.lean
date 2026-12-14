import FrontierResearch.DomainChainSupply

namespace FrontierResearch.DomainChain
open Ty Term Uniform Third Relay

/-- Exchange two first arguments in the supplied body. The self-call
in the receiver may be anywhere. No order or arity test is needed. -/
inductive Swap : Term → Term → Prop where
  | root : SelfCall 0 m → Exchange t u →
      Swap (.app (.lam m) (.lam t)) (.app (.lam m) (.lam u))
  | body : Swap t r → Swap (.lam t) (.lam r)
  | fn : Swap t r → Swap (.app t b) (.app r b)
  | arg : Swap t r → Swap (.app b t) (.app b r)

theorem Swap.flip (s : Swap t u) : Swap u t := by
  induction s with
  | root l ex => exact .root l ex.flip
  | body _ ih => exact .body ih
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

theorem exchange (d : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (s : Swap t r) : Deriv n Γ r a := by
  induction d generalizing r with
  | var => cases s
  | lam cl _ _ ih =>
    cases s with
    | body z => exact .lam cl (ih (by simp [Clean,cl]; exact c) z)
  | app f x y w =>
    cases s with
    | fn z => exact .app (y c z) x.forget
    | arg z => exact .app f.forget (w c z)
    | root sc ex =>
      obtain ⟨_,d⟩ := bodyAt f
      exact .app f.forget (changeBody x c (link sc d.forget rfl) (Descent.change sc d rfl) ex)
  | gen fresh _ _ ih => exact .gen fresh (ih c s)
  | inst _ k cl _ ih => exact .inst (ih c s) k cl

theorem Swap.keep (s : Swap t u) (p : Typable n t) : Typable n u := by
  obtain ⟨_,_,c,d⟩ := p
  obtain ⟨_,w⟩ := normalize d c
  exact ⟨_,_,pruneClean c,exchange w (pruneClean c) s⟩

theorem Swap.iff (s : Swap t u) : Typable n t ↔ Typable n u :=
  ⟨s.keep,s.flip.keep⟩

end FrontierResearch.DomainChain
