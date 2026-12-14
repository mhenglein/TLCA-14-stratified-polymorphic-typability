import FrontierResearch.LateCallExact

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve SpineBound

/-- A call of length q+1. Its first q arguments are successively
shorter delays of a low slot. The last input chooses the outcome. -/
def v (q i : Nat) : Fin (q+3) := ⟨min i q, by omega⟩
def low (q : Nat) : Fin (q+3) := ⟨q+1,by omega⟩
def top (q : Nat) : Fin (q+3) := ⟨q+2,by omega⟩

def front (q : Nat) : Nat → Tree (q+3)
  | 0 => .slot (v q 0)
  | i+1 => .join (front q i) (pad (q-i) (.slot (low q)))

def header (q i : Nat) : Tree (q+3) :=
  .join (.slot (top q)) (pad i (.slot (v q i)))

def test (q : Nat) (x : Fin (q+3)) : List (Tree (q+3)) :=
  .join (front q q) (.slot x) :: (List.range (q+1)).map (header q)

theorem pairs (x : Fin (q+3)) (l : d ≤ q) :
    Pair (test q x) (v q 0) d (v q d) := by
  have e (i) (h : i ≤ q) : At (test q x) (header q i) :=
    .entry (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega),rfl⟩))
  exact ⟨top q,e 0 (Nat.zero_le _),e d l⟩

theorem path (q i j : Nat) : Head (front q i) j (v q 0) (j+i) := by
  induction i generalizing j with
  | zero => exact .slot
  | succ i ih =>
    rw [show j+(i+1)=j+1+i by omega]
    exact .join (ih (j+1))

theorem unique {t : Tree m} (e : Head t j y d) (a : Head t j y' d') :
    y = y' ∧ d = d' := by
  induction e generalizing y' d' with
  | slot => cases a; exact ⟨rfl,rfl⟩
  | later _ ih => cases a with | later b => exact ih b
  | join _ ih => cases a with | join b => exact ih b

/-- Every operator in the example is either the header slot or
an initial segment of the long call. -/
inductive Part (q : Nat) : Tree (q+3) → Prop where
  | value (i : Fin (q+3)) (d) : Part q (pad d (.slot i))
  | pair (d) : Part q (header q d)
  | use (i) (h : i ≤ q) (a : Fin (q+3)) (d) :
      Part q (.join (front q i) (pad d (.slot a)))

theorem part {x : Fin (q+3)} (w : At (test q x) t) : Part q t := by
  induction w with
  | entry e =>
    rcases List.mem_cons.mp e with rfl | h
    · exact .use q (Nat.le_refl _) x 0
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      exact .pair d
  | fn _ ih =>
    generalize e : Tree.join _ _ = z at ih
    cases ih with
    | value _ d => cases d <;> cases e
    | pair => cases e; exact .value _ 0
    | use i h _ _ =>
      cases e
      cases i with
      | zero => exact .value _ 0
      | succ j => exact .use j (by omega) _ _
  | arg _ ih =>
    generalize e : Tree.join _ _ = z at ih
    cases ih with
    | value _ d => cases d <;> cases e
    | pair => cases e; exact .value _ _
    | use => cases e; exact .value _ _
  | under _ ih =>
    generalize e : Tree.later _ = z at ih
    cases ih with
    | value _ d => cases d <;> cases e; exact .value _ _
    | pair => cases e
    | use => cases e

theorem covered (pos : 2 ≤ n) (q k : Nat) (x : Fin (q+3)) :
    LateCall.Covered n k (test q x) := by
  intro f a y d w p l _
  have t := part w
  generalize e : Tree.join f a = z at t
  cases t with
  | value _ j => cases j <;> cases e
  | pair => cases e; cases p; omega
  | use i h _ _ =>
    cases e
    obtain ⟨rfl,rfl⟩ := unique p (path q i 0)
    exact ⟨_,pairs x (by omega)⟩

end FrontierResearch.LateCall
