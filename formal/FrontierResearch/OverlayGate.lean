import FrontierResearch.OverlayProfile

namespace FrontierResearch.Overlay
open Term Ty Only Relay Switch

/-- Keep a demand for v in the scope where u is returned. -/
def guardTerm (u v : Term) := Term.app u.discard v

/-- Two uses of one first projection. At the first use the k remaining
arguments are I. The second use is checked and then discarded. -/
def gate (k : Nat) (u v : Term) :=
  Term.app (.lam (guardTerm (send k u) (.app (.var 0) v.shift))) (first k)

theorem keep (c : Clean (.scope 0) Γ) (h : Deriv n Γ u a) (g : Deriv n Γ v b) :
    Deriv n Γ (guardTerm u v) a := .app (.lam (g.closed c) (h.shift c)) g

theorem guardIff (c : Ready n Γ) (m : Trim n a) :
    Deriv n Γ (guardTerm u v) a ↔ Deriv n Γ u a ∧ ∃ b, Deriv n Γ v b := by
  constructor
  · intro h
    obtain ⟨_,w⟩ := again c m h
    obtain ⟨⟨_,x⟩,_,_,y⟩ := SmallCalls.drop w c.clean
    exact ⟨x.forget,_,y.forget⟩
  · rintro ⟨x,_,y⟩
    exact keep c.clean x y

theorem deliverAt (c : Ready n Γ) (m : Trim n a)
    (p : Deriv n Γ (first k) b) (h : Deriv n (b::Γ) (send k u) a) :
    Deriv n Γ u a := by
  have f := h.plug p c.clean
  rw [send,trailSub,subst,eraseArgument] at f
  exact run c m f (deliver k u)

/-- The first result can be required of either argument below the
threshold. Above it the second argument still needs its own proof. -/
theorem readGate (c : Ready n Γ) (m : Trim n a) (h : Deriv n Γ (gate k u v) a) :
    Deriv n Γ u a ∧ (∃ b, Deriv n Γ v b) ∧ (n ≤ k+1 → Deriv n Γ v a) := by
  obtain ⟨_,w⟩ := again c m h
  obtain ⟨_,_,_,_,g,o,z,_⟩ := w.decompose
  cases g with
  | app f p =>
    obtain ⟨_,r⟩ := bodyAt f
    have next := c.cons (p.forget.closed c.clean) (p.trim c.trim)
    obtain ⟨⟨_,x⟩,_,_,y⟩ := SmallCalls.drop r next.clean
    obtain ⟨_,_,_,t⟩ := appParts y.forget
    have arg := t.plug p.forget c.clean
    rw [eraseArgument] at arg
    have low := x.trim next.trim
    refine ⟨?_,⟨_,arg⟩,?_⟩
    · exact Redirect.finish z (Redirect.replay o (deliverAt c low p.forget x.forget))
    · intro e
      have l := (firstLocked p.forget c.clean e).2
      have i := (Route.replace (v := u.shift) .atCall y.forget next.clean rfl l).1
      have j := Route.replace (trailRoute k (v := v.shift) .atCall) x.forget next.clean rfl l
      exact Redirect.finish z (Redirect.replay o (deliverAt c low p.forget (j.2 i)))

theorem share (pos : 2 ≤ n) (k : Nat) (c : Clean (.scope 0) Γ)
    (h : Deriv n Γ u a) (g : Deriv n Γ v a) : Deriv n Γ (gate k u v) a := by
  have ca := h.closed c
  have p := monoFirst (n := n) k c ca
  have cb := p.closed c
  have cp := List.forall_mem_cons.mpr ⟨cb,c⟩
  have x : Deriv n (.arr a (waitFor k a)::Γ) (.var 0) (.arr a (waitFor k a)) := .var rfl
  exact .app (.lam cb (keep cp (trailType pos k ca (.app x (h.shift c))) (.app x (g.shift c)))) p

theorem split (hi : k+2 ≤ n) (c : Clean (.scope 0) Γ)
    (h : Deriv n Γ u a) (g : Deriv n Γ v b) : Deriv n Γ (gate k u v) a := by
  have cb := selectorClosed k
  have cp := List.forall_mem_cons.mpr ⟨cb,c⟩
  have x : Deriv n (selector k::Γ) (.var 0) (selector k) := .var rfl
  have w := Deriv.app (startCall x hi (g.closed c)) (g.shift c)
  exact .app (.lam cb (keep cp (insertOne (h.shift c) cp rfl hi) w)) (SmallCalls.anywhere k n Γ)

theorem gateIff (pos : 2 ≤ n) (le : n ≤ k+1) (c : Ready n Γ) (m : Trim n a) :
    Deriv n Γ (gate k u v) a ↔ Deriv n Γ u a ∧ Deriv n Γ v a := by
  constructor
  · intro d
    obtain ⟨x,_,y⟩ := readGate c m d
    exact ⟨x,y le⟩
  · exact fun ⟨x,y⟩ => share pos k c.clean x y

theorem release (hi : k+2 ≤ n) : Equal n (gate k u v) (guardTerm u v) := by
  intro Γ a c m
  rw [guardIff c m]
  constructor
  · intro d
    obtain ⟨x,y,_⟩ := readGate c m d
    exact ⟨x,y⟩
  · exact fun ⟨x,_,y⟩ => split hi c.clean x y

end FrontierResearch.Overlay
