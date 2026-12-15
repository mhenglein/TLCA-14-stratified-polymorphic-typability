import FrontierResearch.CrossingFamily

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay

variable {s : Family Term} {e : Edge}

/-- In a fixed environment a locked selector enforces a single input.
Replace the argument of one surviving call by the whole family. -/
theorem combine (pos : 2 ≤ n) (j : Nat) (c : Ready n Γ) (m : Trim n a)
    (p : Deriv n Γ (first k) b) (l : Locked n b)
    (ds : s.All fun u => Deriv n (b::Γ) (e.call k u) a) :
    Deriv n Γ (e.plug (s.fold j id)) a := by
  have cp := List.forall_mem_cons.mpr ⟨p.closed c.clean,c.clean⟩
  have xs : s.All fun u => Deriv n Γ (id u) b.input := by
    apply ds.mapAll
    intro u d
    have w := ((e.swap k u u).replace d cp rfl l).1.plug p c.clean
    rw [eraseArgument] at w
    exact w
  obtain ⟨u,d⟩ := ds.pick
  have r := ((e.swap k u (s.fold j id)).replace d cp rfl l).2
  exact e.finish c m p (r ((build pos j c.clean xs).shift c.clean))

/-- At the application itself one can first fix the type of its
distinguished child, then build every call with that same selector. -/
theorem bind (pos : 2 ≤ n) (j k : Nat) (c : Clean (.scope 0) Γ) (cl : Closed b)
    (ds : s.All fun u => Deriv n Γ u b)
    (use : ∀ p u, Deriv n (p::Γ) (send k u) b → Deriv n (p::Γ) (e.call k u) a) :
    Deriv n Γ (linked k j e s) a := by
  have p := monoFirst (n := n) k c cl
  have cb := p.closed c
  have cp := List.forall_mem_cons.mpr ⟨cb,c⟩
  have x : Deriv n (.arr b (waitFor k b)::Γ) (.var 0) (.arr b (waitFor k b)) := .var rfl
  refine .app (.lam cb (build pos j cp ?_)) p
  exact ds.mapAll fun u d => use _ u (trailType pos k cl (.app x (d.shift c)))

/-- Closing the result happens after discharging the new selector. -/
theorem distribute (pos : 2 ≤ n) (le : n ≤ j+1) (k : Nat) (c : Ready n Γ) (m : Trim n a)
    (d : Deriv n Γ (e.plug (s.fold j id)) a) : Deriv n Γ (linked k j e s) a := by
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
  apply Redirect.finish g
  apply Redirect.replay o
  cases e <;> simp only [Edge.plug] at core
  · cases core with
    | app h v =>
      have ds := (read pos le c (v.trim c.trim)).mp v.forget
      exact bind pos j k c.clean (v.forget.closed c.clean) ds
        fun _ _ z => .app (h.forget.shift c.clean) z
  · cases core with
    | app h v =>
      have ds := (read pos le c (h.trim c.trim)).mp h.forget
      exact bind pos j k c.clean (h.forget.closed c.clean) ds
        fun _ _ z => .app z (v.forget.shift c.clean)

theorem locked (pos : 2 ≤ n) (le : n ≤ j+1) (lo : n ≤ k+1) :
    Equal n (linked k j e s) (e.plug (s.fold j id)) := by
  intro Γ a c m
  refine ⟨?_,distribute pos le k c m⟩
  intro d
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
  cases core with
  | app h p =>
    obtain ⟨_,b⟩ := bodyAt h
    have next := c.cons (p.forget.closed c.clean) (p.trim c.trim)
    have y := b.trim next.trim
    have ds := (read pos le next y).mp b.forget
    have l := (firstLocked p.forget c.clean lo).2
    exact Redirect.finish g (Redirect.replay o (combine pos j c y p.forget l ds))

theorem free (pos : 2 ≤ n) (le : n ≤ j+1) (hi : k+2 ≤ n) :
    Equal n (linked k j e s) (s.fold j e.plug) := by
  intro Γ a c m
  rw [read pos le c m]
  constructor
  · intro d
    obtain ⟨_,w⟩ := again c m d
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app h p =>
      obtain ⟨_,b⟩ := bodyAt h
      have next := c.cons (p.forget.closed c.clean) (p.trim c.trim)
      have y := b.trim next.trim
      have ds := (read pos le next y).mp b.forget
      exact ds.mapAll fun _ z => Redirect.finish g (Redirect.replay o (e.finish c y p.forget z))
  · intro ds
    have cl := selectorClosed k
    have cp := List.forall_mem_cons.mpr ⟨cl,c.clean⟩
    exact .app (.lam cl (build pos j cp (ds.mapAll fun _ z => e.insert c.clean hi z)))
      (SmallCalls.anywhere k n Γ)

end FrontierResearch.Crossing
