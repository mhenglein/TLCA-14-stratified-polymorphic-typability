import FrontierResearch.DomainChainNext

namespace FrontierResearch.DomainChain
open Ty Term Uniform Relay

/-- As in first-argument descent, but charge the ignored lambdas
when the chosen input returns its own first parameter. -/
inductive Trace : Nat → Nat → Term → Prop where
  | stop : Trace i 0 t
  | call : Trace i 1 (.app (.var i) u)
  | enter : Trace 0 j u → Trace i (j+2) (.app (.var i) (.lam u))
  | last : Delay 0 k u → Trace i (k+2) (.app (.var i) (.lam u))
  | fn : Trace i j t → Trace i j (.app t u)
  | arg : Trace i j t → Trace i j (.app u t)
  | body : Trace (i+1) j u → Trace i j (.lam u)

theorem extend (f : Descent.Follow i j t) : Trace i j t := by
  induction f with
  | stop => exact .stop
  | call => exact .call
  | enter _ ih => exact .enter ih
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | body _ ih => exact .body ih

theorem returned (h : Marked n x a) (d : Reduced n Γ (.lam u) a q)
    (c : Clean (.scope 0) Γ) (s : Delay 0 k u) : k+2 ≤ depth x a := by
  generalize eq : Term.lam u = v at d
  induction d with
  | var | app => cases eq
  | @lam b _ _ _ _ _ _ f =>
    cases eq
    have g := s.carries f.forget (a := b) rfl (tipOccurs (x := x) h.1)
    rw [depth,forkCost]
    split <;> omega
  | gen _ v f ih =>
    obtain ⟨b,_,l⟩ := h.peel (f.forget.closed c) v
    rw [depth,l]
    exact ih b c eq
  | inst f => cases eq; exact (noOpenLambda f).elim

theorem cost (s : Trace i j t) (d : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a) (h : Marked n x a) :
    j < depth x a := by
  induction s generalizing Γ r q a with
  | stop => exact Nat.pos_of_ne_zero (tipOccurs h.1)
  | call =>
    obtain ⟨_,_,f,_⟩ := appParts d.forget
    obtain ⟨_,g,l⟩ := h.call f c e
    have := tipOccurs g.1
    omega
  | enter _ ih =>
    obtain ⟨_,_,_,_,b,_,_,_⟩ := d.decompose
    cases b with
    | app f u =>
      obtain ⟨_,g,l⟩ := h.call f.forget c e
      obtain ⟨_,_,v,cl,z,y⟩ := g.binder u c
      have := ih v (by simp [Clean,cl]; exact c) rfl z
      omega
  | last del =>
    obtain ⟨_,_,_,_,b,_,_,_⟩ := d.decompose
    cases b with
    | app f u =>
      obtain ⟨_,g,l⟩ := h.call f.forget c e
      have := returned g u c del
      omega
  | fn _ ih =>
    obtain ⟨_,_,_,_,b,_,_,_⟩ := d.decompose
    cases b with | app f _ => exact ih f c e h
  | arg _ ih =>
    obtain ⟨_,_,_,_,b,_,_,_⟩ := d.decompose
    cases b with | app _ u => exact ih u c e h
  | body _ ih =>
    obtain ⟨_,_,_,_,b,_,_,_⟩ := d.decompose
    cases b with | lam cl _ f => exact ih f (by simp [Clean,cl]; exact c) e h

theorem limit (sc : SelfCall 0 m) (s : Trace 0 j t)
    (v : Typable n (.app (.lam m) (.lam t))) : j+2 ≤ n := by
  obtain ⟨_,_,c,d⟩ := v
  obtain ⟨_,_,f,u⟩ := appParts d
  obtain ⟨_,p⟩ := normalize f c
  obtain ⟨_,q⟩ := normalize u c
  obtain ⟨_,b⟩ := bodyAt p
  have cg := pruneClean (n := n) c
  obtain ⟨_,_,_,_,w,cl,z,l,h⟩ := supply q cg (link sc b.forget rfl)
    (Descent.change sc b rfl) (fun _ e => (noTip sc b.forget rfl e).elim)
  have := cost s w (List.forall_mem_cons.mpr ⟨cl,cg⟩) rfl ⟨z,h⟩
  omega

theorem observed (s : Steps k t v) (z : Inside (.app (.lam m) (.lam u)) v)
    (h : SelfCall 0 m) (p : Trace 0 j u) (ok : Typable n t) : j+2 ≤ n :=
  limit h p ((ok.steps s).inside z)

end FrontierResearch.DomainChain
