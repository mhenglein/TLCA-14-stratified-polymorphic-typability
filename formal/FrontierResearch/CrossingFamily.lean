import FrontierResearch.OverlayLaws

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay

/-- A nonempty finite set of demands, retaining parentheses and repetitions. -/
inductive Family (α : Type) where
  | tip (u : α)
  | join (s t : Family α)

def Family.fold (j : Nat) (f : α → Term) : Family α → Term
  | .tip u => f u
  | .join s t => gate j (s.fold j f) (t.fold j f)

def Family.All (P : α → Prop) : Family α → Prop
  | .tip u => P u
  | .join s t => s.All P ∧ t.All P

variable {P Q : α → Prop} {s : Family α} {f : α → Term}

theorem Family.All.mapAll (h : s.All P) (g : ∀ u, P u → Q u) : s.All Q := by
  induction s with
  | tip u => exact g u h
  | join _ _ l r => exact And.intro (l h.1) (r h.2)

theorem Family.All.pick (h : s.All P) : ∃ u, P u := by
  induction s with
  | tip u => exact ⟨u,h⟩
  | join _ _ l _ => exact l h.1

theorem build (pos : 2 ≤ n) (j : Nat) (c : Clean (.scope 0) Γ)
    (h : s.All fun u => Deriv n Γ (f u) a) : Deriv n Γ (s.fold j f) a := by
  induction s with
  | tip _ => exact h
  | join _ _ l r => exact share pos j c (l h.1) (r h.2)

theorem read (pos : 2 ≤ n) (le : n ≤ j+1) (c : Ready n Γ) (m : Trim n a) :
    Deriv n Γ (s.fold j f) a ↔ s.All fun u => Deriv n Γ (f u) a := by
  induction s with
  | tip _ => rfl
  | join _ _ l r => rw [Family.fold,gateIff pos le c m,l,r,Family.All]

/-- Either immediate edge of a single application. -/
inductive Edge where
  | arg (h : Term)
  | fn (v : Term)

def Edge.plug : Edge → Term → Term
  | .arg h, u => .app h u
  | .fn v, u => .app u v

def Edge.call (k : Nat) : Edge → Term → Term
  | .arg h, u => .app h.shift (send k u)
  | .fn v, u => .app (send k u) v.shift

def linked (k j : Nat) (e : Edge) (s : Family Term) :=
  Term.app (.lam (s.fold j (e.call k))) (first k)

theorem Edge.swap (e : Edge) (k : Nat) (u v : Term) :
    Route u.shift v.shift (e.call k u) (e.call k v) := by
  cases e with
  | arg => exact .right (trailRoute k .atCall)
  | fn => exact .left (trailRoute k .atCall)

theorem Edge.finish (e : Edge) (c : Ready n Γ) (m : Trim n a)
    (p : Deriv n Γ (first k) b) (h : Deriv n (b::Γ) (e.call k u) a) :
    Deriv n Γ (e.plug u) a := by
  have d := h.plug p c.clean
  cases e <;> simp only [call,send,subst,trailSub,eraseArgument] at d
  · exact run c m d (deliver k u).arg
  · exact run c m d (deliver k u).fn

theorem unchanged (k i : Nat) (t : Term) : Relay.Insert k i t t := by
  induction t generalizing i with
  | var => exact .var
  | app _ _ x y => exact .app (x _) (y _)
  | lam _ ih => exact .lam (ih _)

theorem Edge.insert (e : Edge) (c : Clean (.scope 0) Γ) (hi : k+2 ≤ n)
    (h : Deriv n Γ (e.plug u) a) :
    Deriv n (selector k::Γ) (e.call k u) a := by
  have cp := List.forall_mem_cons.mpr ⟨selectorClosed k,c⟩
  apply Insert.replay _ (h.shift c) cp (i := 0) rfl hi
  cases e with
  | arg => exact .app (unchanged _ _ _) .copy
  | fn => exact .app .copy (unchanged _ _ _)

end FrontierResearch.Crossing
