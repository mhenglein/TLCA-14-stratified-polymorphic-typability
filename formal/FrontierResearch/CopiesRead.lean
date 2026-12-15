import FrontierResearch.CopiesInput
import FrontierResearch.CopiesChoice
import FrontierResearch.OverlayPaths

namespace FrontierResearch.Copies
open Ty Term Overlay

open Relay Switch

def Present (n : Nat) (Γ : List Ty) (t : Term) :=
  ∃ a q, Reduced n Γ t a q

theorem application (d : Present n Γ (.app f t)) :
    ∃ a b q r, Reduced n Γ f (.arr a b) q ∧ Reduced n Γ t a r := by
  obtain ⟨_,_,w⟩ := d
  obtain ⟨_,_,_,_,v,_⟩ := w.decompose
  cases v with
  | app x y => exact ⟨_,_,_,_,x,y⟩

theorem guarded (c : Ready n Γ) (d : Present n Γ (guardTerm t u)) :
    Present n Γ t ∧ Present n Γ u := by
  obtain ⟨_,_,w⟩ := d
  obtain ⟨⟨_,x⟩,h⟩ := SmallCalls.drop w c.clean
  exact ⟨⟨_,_,x⟩,h⟩

theorem common (c : Ready (k+1) Γ)
    (d : Reduced (k+1) Γ (gate k t u) a q) :
    Deriv (k+1) Γ t a ∧ Deriv (k+1) Γ u a := by
  obtain ⟨l,_,r⟩ := readGate c (d.trim c.trim) d.forget
  exact ⟨l,r (Nat.le_refl _)⟩

structure Slot (k : Nat) (Γ : List Ty) (i : Nat) (p : Ty) : Prop where
  found : Γ[i]? = some p
  supplies : Deriv (k+1) Γ (first k) p
  closed : Closed p.input

theorem Slot.next (s : Slot k Γ i p) (c : Ready (k+1) Γ) (a : Ty) :
    Slot k (a::Γ) (i+1) p := by
  have b := s.supplies.shift (b := a) c.clean
  rw [shift,firstRen] at b
  exact ⟨s.found,b,s.closed⟩

theorem Slot.lock (s : Slot k Γ i p) (c : Ready (k+1) Γ) : Locked (k+1) p :=
  (firstLocked s.supplies c.clean (Nat.le_refl _)).2

/-- Redirect the single read to a fresh variable of the fixed input
type. Other occurrences of the shared slot stay in the original context. -/
theorem readBack (s : Slot k Γ i p) (c : Ready (k+1) Γ) (m : Trim (k+1) b)
    (d : Deriv (k+1) Γ (read k o i) b) :
    Deriv (k+1) (p.input::Γ) (.var 0) b := by
  let ρ : Nat → Nat := fun j => if j = i then 0 else j+1
  have moved := d.move (Δ := p::Γ) (ρ := ρ) c.clean (by
    intro j a f
    left
    by_cases e : j = i
    · subst j; rw [s.found] at f; cases f
      simp [ρ]
    · simp [ρ,e,f])
  rw [read,trailRen,ren,ren,ren,show ρ i = 0 from if_pos rfl] at moved
  have sup := s.supplies.shift (b := p.input) c.clean
  rw [shift,firstRen] at sup
  have mt := c.trim p (List.mem_of_getElem? s.found)
  have g := c.cons s.closed (trimInput mt)
  have h : Change k 0 (trail k (.app (.var 0) (.var (ρ o))))
      (trail k (.app (first k) (.var 0))) := Change.use.trail k
  have t := h.replay moved (c.cons (s.supplies.closed c.clean) mt).clean
    rfl (s.lock c) (Δ := p.input::Γ) rfl (by
      intro j ne; cases j with
      | zero => contradiction
      | succ => rfl) g.clean sup
  exact run g m t (deliver k _)

/-- Only the leading quantifiers can intervene between a read and
its use as operator. -/
theorem readArrow (s : Slot k Γ i p) (c : Ready (k+1) Γ) (m : Trim (k+1) (.arr a b))
    (d : Deriv (k+1) Γ (read k o i) (.arr a b)) :
    ∃ j, Opens (k+1) p.input (.arr a b) j := by
  have g := c.cons s.closed (trimInput (c.trim _ (List.mem_of_getElem? s.found)))
  obtain ⟨_,w⟩ := again g m (readBack s c m d)
  exact Redirect.lookupArrow w rfl

theorem bodyCheck (c : Ready n Γ) (d : Reduced n Γ (testFn t) (.arr a b) q) :
    Present n (a::Γ) t := by
  obtain ⟨_,w⟩ := bodyAt d
  exact (SmallCalls.drop w (c.cons (d.forget.closed c.clean).1 (d.trim c.trim).1).clean).2

end FrontierResearch.Copies
