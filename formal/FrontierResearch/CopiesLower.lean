import FrontierResearch.CopiesForbid

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- Read true at the outer scope. Use the same assignment throughout
the term, including every occurrence of a repeated index. -/
noncomputable def flags (p : Nat → Ty) (i : Fin m) : Bool := by
  classical
  exact if Moves (p i.val).input.input then false else true

theorem flagFalse (p : Nat → Ty) (i : Fin m) :
    flags p i = false ↔ Moves (p i.val).input.input := by
  classical
  simp [flags]

theorem flagTrue (p : Nat → Ty) (i : Fin m) :
    flags p i = true ↔ ¬ Moves (p i.val).input.input := by
  classical
  simp [flags]

theorem validClause (c : Ready (k+1) Γ)
    (s : ∀ i : Fin m, Calibrated k Γ i.val (p i.val))
    (j : Clause (Fin m)) (h : Present (k+1) Γ (emit k j)) : Holds (flags p) j := by
  cases j with
  | exclude a b =>
    rw [Holds,flagFalse,flagFalse]
    exact Classical.byContradiction fun bad => forbidPair c (s a) (s b) h
      (fun x => bad (.inl x)) (fun x => bad (.inr x))
  | require a b =>
    rw [Holds,flagTrue,flagTrue]
    by_cases g : Moves (p a.val).input.input
    · exact .inr (forbidEither c (s a) (s b) h g)
    · exact .inl g
  | branch a b r =>
    rw [Holds,flagFalse,flagTrue,flagTrue]
    by_cases x : Moves (p a.val).input.input
    · exact .inl x
    by_cases y : Moves (p b.val).input.input
    · exact .inr (.inr (forbidFork c (s a) (s b) (s r) h x y))
    · exact .inr (.inl y)

/-- Keep the calibrated types for the lower-order boundary. -/
theorem readChoices {cs : List (Clause (Fin m))} (h : Typable (k+1) (program k cs)) :
    ∃ p : Nat → Ty, (∀ i : Fin m, Trim (k+1) (p i.val).input ∧ Choice (p i.val).input) ∧
      Satisfies (flags p) cs := by
  obtain ⟨Γ,p,_,_,x,w⟩ := Overlap.unpack ((abstractBody (by omega)).mp h)
  have c : Ready (k+1) (Word.env m p Γ) := ⟨x.allClean,x.allTrim⟩
  have all : ∀ t ∈ entries k cs, Present (k+1) (Word.env m p Γ) t :=
    fun _ ht => Overlap.seen (JointSupply.member ht) w
  rw [entries,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map] at all
  have s : ∀ i : Fin m, Calibrated k (Word.env m p Γ) i.val (p i.val) := by
    intro i
    have v := x.supplier i.isLt
    rw [Overlap.lift,firstRen] at v
    exact calibrations c (Word.lookup i.isLt) v (all.1 i (List.mem_finRange _))
  refine ⟨p,fun i => ⟨?_,(s i).choice⟩,fun j hj => validClause c s j (all.2 j hj)⟩
  exact trimInput (c.trim _ (List.mem_of_getElem? (s i).found))

/-- Necessity needs no lower bound of three. It also applies in
orders where the reverse implication can fail. -/
theorem readFlags {cs : List (Clause (Fin m))} (h : Typable (k+1) (program k cs)) :
    ∃ v, Satisfies v cs := by
  obtain ⟨p,_,h⟩ := readChoices h
  exact ⟨flags p,h⟩

end FrontierResearch.Copies
