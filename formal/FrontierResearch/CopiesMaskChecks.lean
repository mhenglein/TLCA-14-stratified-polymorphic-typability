import FrontierResearch.CopiesCircuit
import FrontierResearch.CopiesMaskSize

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- With two singleton groups both cells must be taken. Any one of
the four possible ordered conflicts then suffices for rejection. -/
def eitherConflict : Circuit (Pair 2 1) 0 :=
  .gate false (.pin (.bit ((0,0),(0,0)))) (.pin (.bit ((0,0),(1,0))))
    (.gate false (.pin (.bit ((1,0),(0,0)))) (.pin (.bit ((1,0),(1,0))))
      (.gate false (.earlier 0) (.earlier 1) (.out (.earlier 0))))

theorem fourInputs (x : Pair 2 1 → Bool) :
    eitherConflict.run x = true ↔ ∃ e, x e = true := by
  change ((x ((1,0),(0,0)) || x ((1,0),(1,0))) ||
    (x ((0,0),(0,0)) || x ((0,0),(1,0)))) = true ↔ _
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((a|a)|(a|a)) <;> exact ⟨_,a⟩
  · rintro ⟨⟨⟨i,v⟩,⟨j,w⟩⟩,h⟩
    have u : v = 0 := by omega
    have t : w = 0 := by omega
    subst v w
    have a : i = 0 ∨ i = 1 := by omega
    have b : j = 0 ∨ j = 1 := by omega
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [h]

theorem circuitWorks (n : Nat) (pos : 2 ≤ n) (x : Pair 2 1 → Bool) :
    eitherConflict.run x = true ↔ ¬ Typable n (maskedTerm n x) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [fourInputs,maskedTerm,Nat.add_sub_cancel,hitExact pos]
    constructor
    · rintro ⟨⟨⟨i,v⟩,⟨j,w⟩⟩,h⟩ ⟨S,hit,free⟩
      have all (i : Fin 2) (a : Fin 1) : S (cell i a) := by
        obtain ⟨b,f⟩ := (groupHit S).mp hit i
        rwa [show a = b by omega]
      exact (avoidMask S x).mp free i v j w h (all _ _) (all _ _)
    · intro fail
      apply Classical.byContradiction
      intro no
      apply fail
      refine ⟨fun _ => True,(groupHit _).mpr (fun _ => ⟨0,trivial⟩),
        (avoidMask (fun _ => True) x).mpr ?_⟩
      intro i v j w h
      exact (no ⟨_,h⟩).elim

theorem smallCircuit :
    eitherConflict.gates = 3 ∧ eitherConflict.run (fun _ => false) = false ∧
    eitherConflict.run (fun _ => true) = true := by decide

theorem cliqueBoundary (n : Nat) (pos : 2 ≤ n) :
    Typable n (maskedTerm n (missing 0 (m := 0) (fun _ => false))) ∧
    ¬ Typable n (maskedTerm n (missing 1 (m := 0) (fun _ => false))) ∧
    Typable n (maskedTerm n (missing 2 (m := 2) (fun _ => true))) ∧
    ¬ Typable n (maskedTerm n (missing 2 (m := 2) (fun _ => false))) := by
  simp only [maskedExact n pos]
  refine ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,?_,⟨id,fun _ _ ne => ⟨ne,rfl⟩⟩,?_⟩
  · rintro ⟨f,_⟩
    exact Fin.elim0 (f 0)
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true (h 0 1 (by decide)).2

end FrontierResearch.Copies
