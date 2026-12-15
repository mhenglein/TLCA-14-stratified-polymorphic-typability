import FrontierResearch.CopiesChainExact
import FrontierResearch.CopiesGraph

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- Three consecutive identity slots per vertex. -/
def position (v : Fin m) (r : Fin 3) : Fin (3*m) := ⟨3*v.val+r.val,by omega⟩

def palette (v : Fin m) := (List.finRange 3).map (position v)

def clashes (e : Fin m × Fin m) :=
  (List.finRange 3).map (fun r => (position e.1 r,position e.2 r))

/-- The untyped term for the graph. Only n and the graph are read. -/
def threeTerm (n : Nat) (es : List (Fin m × Fin m)) :=
  hitTerm (n-1) ((List.finRange m).map palette) (es.flatMap clashes)

theorem positionEq (i j : Fin m) (r s : Fin 3) :
    position i r = position j s ↔ i = j ∧ r = s := by
  constructor
  · intro e
    have z := congrArg Fin.val e
    simp only [position] at z
    constructor <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem selectColour (S : Fin (3*m) → Prop) (es : List (Fin m × Fin m)) :
    ((∀ c ∈ (List.finRange m).map palette, ∃ i ∈ c, S i) ∧
      ∀ e ∈ es.flatMap clashes, S e.1 → ¬ S e.2) ↔
    ((∀ v, ∃ r, S (position v r)) ∧
      ∀ e ∈ es, ∀ r, S (position e.1 r) → ¬ S (position e.2 r)) := by
  simp only [List.forall_mem_map,List.forall_mem_flatMap,clashes,palette]
  simp
  intro _
  constructor
  · intro h i
    obtain ⟨_,⟨r,rfl⟩,e⟩ := h i
    exact ⟨r,e⟩
  · intro h i
    obtain ⟨r,e⟩ := h i
    exact ⟨_,⟨r,rfl⟩,e⟩

/-- Selecting extra colours at a vertex does no harm. One that remains
per vertex suffices, and no selected position survives at both ends. -/
theorem graphHit (es : List (Fin m × Fin m)) :
    IndependentHit ((List.finRange m).map palette) (es.flatMap clashes) ↔
      ThreeColourable es := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨one,apart⟩ := (selectColour S es).mp h
    refine ⟨fun v => (one v).choose,?_⟩
    intro e he eq
    have s := (one e.1).choose_spec
    change (one e.1).choose = (one e.2).choose at eq
    rw [eq] at s
    exact apart e he _ s (one e.2).choose_spec
  · rintro ⟨c,h⟩
    let S (i : Fin (3*m)) := ∃ v, position v (c v) = i
    refine ⟨S,(selectColour S es).mpr ⟨fun v => ⟨c v,v,rfl⟩,?_⟩⟩
    intro e he r u w
    simp only [S,positionEq,exists_eq_left] at u w
    exact h e he (u.trans w.symm)

/-- For the displayed order rule, a uniform reduction starting at two. -/
theorem threeExact (n : Nat) (pos : 2 ≤ n) (es : List (Fin m × Fin m)) :
    Typable n (threeTerm n es) ↔ ThreeColourable es := by
  cases n with
  | zero => omega
  | succ k => exact (hitExact pos _ _).trans (graphHit es)

end FrontierResearch.Copies
