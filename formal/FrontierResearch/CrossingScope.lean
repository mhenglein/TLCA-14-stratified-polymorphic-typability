import FrontierResearch.CrossingLeaf

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay

variable {s : Family α} {B U : α → Term}

def network (k j : Nat) (s : Family α) (B U : α → Term) :=
  Term.app (.lam (s.fold j fun i => branch k (B i) (U i))) (first k)

def common (j : Nat) (s : Family α) (B U : α → Term) :=
  Term.app (.lam (s.fold j B)) (s.fold j U)

theorem Family.All.zip (x : s.All P) (y : s.All Q) (f : ∀ i, P i → Q i → R i) :
    s.All R := by
  induction s with
  | tip i => exact f i x y
  | join _ _ l r => exact And.intro (l x.1 y.1) (r x.2 y.2)

/-- The paired leaves may have different bodies, different inputs and
arbitrary sharing of free variables. A missing use still checks its input. -/
theorem commonScope (pos : 2 ≤ n) (le : n ≤ j+1) (lo : n ≤ k+1) :
    Equal n (network k j s B U) (common j s B U) := by
  intro Γ a c m
  constructor <;> intro d <;>
    obtain ⟨_,w⟩ := again c m d <;>
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose <;>
    apply Redirect.finish g <;> apply Redirect.replay o
  · cases core with
    | app f p =>
      obtain ⟨_,b⟩ := bodyAt f
      have mp := p.trim c.trim
      have cp := c.cons (p.forget.closed c.clean) mp
      have ma := b.trim cp.trim
      have ds := (read pos le cp ma).mp b.forget
      have l := (firstLocked p.forget c.clean lo).2
      have z := ds.mapAll fun _ x => recover c ma p.forget mp l x
      have h := build (f := U) pos j c.clean (z.mapAll fun _ v => v.1)
      have cl := h.closed c.clean
      have cq := c.cons cl (trimInput mp)
      exact .app (.lam cl (build pos j cq.clean (z.mapAll fun _ v => v.2))) h
  · cases core with
    | app f p =>
      obtain ⟨_,b⟩ := bodyAt f
      have mp := p.trim c.trim
      have cp := c.cons (p.forget.closed c.clean) mp
      have ma := b.trim cp.trim
      have ds := (read pos le cp ma).mp b.forget
      have us := (read pos le c mp).mp p.forget
      have t := monoFirst (n := n) k c.clean (p.forget.closed c.clean)
      have cl := t.closed c.clean
      have cq := List.forall_mem_cons.mpr ⟨cl,c.clean⟩
      exact .app (.lam cl (build pos j cq
        (us.zip ds fun _ x y => sendBody pos k c.clean x y))) t

theorem localScope (pos : 2 ≤ n) (le : n ≤ j+1) (hi : k+2 ≤ n) :
    Equal n (network k j s B U) (s.fold j fun i => localResult (B i) (U i)) := by
  intro Γ a c m
  rw [read pos le c m]
  constructor
  · intro d
    obtain ⟨_,w⟩ := again c m d
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app f p =>
      obtain ⟨_,b⟩ := bodyAt f
      have mp := p.trim c.trim
      have cp := c.cons (p.forget.closed c.clean) mp
      have ma := b.trim cp.trim
      have ds := (read pos le cp ma).mp b.forget
      exact ds.mapAll fun _ z => Redirect.finish g
        (Redirect.replay o (discharge c ma p.forget mp z))
  · intro ds
    have cl := selectorClosed k
    have cp := List.forall_mem_cons.mpr ⟨cl,c.clean⟩
    exact .app (.lam cl (build pos j cp (ds.mapAll fun _ z => sendLocal hi c m z)))
      (SmallCalls.anywhere k n Γ)

end FrontierResearch.Crossing
