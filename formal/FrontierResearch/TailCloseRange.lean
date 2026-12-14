import FrontierResearch.TailCloseRules

namespace FrontierResearch.TailClose
open Span TailDemand

def Inside (k N : Nat) (rs : List Rule) :=
  ∀ r ∈ rs, r.low < N ∧ r.high < N ∧ r.gap ≤ k+1

theorem sizePos (t : Tree m) : 0 < size t := by
  cases t <;> simp only [size] <;> omega

theorem ranges (t : Tree m) (g : m ≤ b) (z : b + size t ≤ N) :
    Inside k N (rules k b t) := by
  induction t generalizing b with
  | slot i =>
    simp only [size] at z
    intro r h
    simp only [rules,List.mem_singleton] at h
    subst r
    exact ⟨by dsimp; omega,by dsimp; omega, Nat.zero_le _⟩
  | later t ih =>
    simp only [size] at z
    have := sizePos t
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
    · exact ih (by omega) (by omega) _ p
  | join f a x y =>
    simp only [size] at z
    have := sizePos a
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
    rcases List.mem_cons.mp p with rfl | q
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.le_refl _⟩
    rcases List.mem_append.mp q with u | v
    · exact x (by omega) (by omega) _ u
    · exact y (by omega) (by omega) _ v

theorem contained (ts : List (Tree m)) (g : m ≤ b) (z : b + count ts ≤ N) :
    Inside k N (forest k b ts) := by
  induction ts generalizing b with
  | nil => simp [Inside,forest]
  | cons t ts ih =>
    rw [count] at z
    intro r h
    rw [forest] at h
    rcases List.mem_append.mp h with u | v
    · exact ranges t g (by omega) _ u
    · exact ih (by omega) (by omega) _ v

end FrontierResearch.TailClose
