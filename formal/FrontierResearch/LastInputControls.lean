import FrontierResearch.LastInputExact

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve

/-- r=0, y=1, x=2, z=3, w=4. Vary just the final link. -/
def exampleTail (i : Fin 5) : Tail 5 := ⟨.slot 3, fun _ => (2,0), .slot i⟩

def tests (p : Nat) (i : Fin 5) := before p 0 1 2 [exampleTail i]

def heights (p : Nat) (i : Fin 5) :=
  if i = 0 then 4*p+7 else if i = 1 then 3*p+5 else if i = 2 then 2*p+4
  else if i = 3 then 2*p+3 else p+2

theorem middles (p) (i : Fin 5) (l : j ≤ p) :
    Good (p+1) (heights p) ((exampleTail i).feed j (.join (.slot 1) (.slot 3))) (p+1-j) := by
  induction j with
  | zero => exact .call .slot (by simp [height,heights]; omega)
  | succ j ih =>
    have e := ih (by omega)
    rw [show p+1-j = p+1-(j+1)+1 by omega] at e
    exact .skip e .slot

theorem quiet (p) (i : Fin 5) :
    Span.Quiet (Reveal.graphOf 5 (p+1) (.lam (collect (tests p i)))) := by
  apply Reserve.balanced (h := heights p)
  intro t ht
  simp only [tests,before,pair,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,.call .slot (by simp [height,heights]; omega)⟩
  · exact ⟨_,.call (padded .slot _) (by rw [padHeight]; simp [height,heights]; omega)⟩
  · have e := middles p i (Nat.le_refl _)
    rw [show p+1-p = 1 by omega] at e
    exact ⟨_,.skip e .slot⟩

theorem fresh (p) : Pass (p+1) (after p 0 1 2 [exampleTail 4]) := by
  refine ⟨heights p,?_,?_⟩
  · intro i
    unfold heights
    repeat' first | split | omega
  · intro t ht
    simp [after,pair,Tail.split,exampleTail] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨True.intro,True.intro,fun _ => by simp [lengthAt,result,heights]; omega⟩
    · refine ⟨True.intro,?_,fun _ => ?_⟩
      · exact (counts (padded (.slot (h := heights p) (k := p+1)) _)).1
      · rw [(padEnough _ _ _ _).2]
        simp [lengthAt,result,heights]; omega
    · exact ⟨True.intro,True.intro,fun _ => by simp [lengthAt,result,heights]; omega⟩
    · exact ⟨True.intro,True.intro,fun _ => by simp [lengthAt,result,heights]; omega⟩

theorem onlyFresh (q : Pass (p+1) (after p 0 1 2 [exampleTail i])) : i = 4 := by
  obtain ⟨h,_,z⟩ := q
  have e := (z (.join (.slot 0) (.slot 1)) (by simp [after,pair])).2.2 rfl
  have f := (z (.join (.slot 0) (pad (p+1) (.slot 2))) (by simp [after,pair])).2.2 rfl
  have a := (z (.join (.slot 1) (.slot 3)) (by simp [after,Tail.split,exampleTail])).2.2 rfl
  have b := (z (.join (.slot 2) (.slot i)) (by simp [after,Tail.split,exampleTail])).2.2 rfl
  rw [(padEnough _ _ _ _).2] at f
  simp only [lengthAt,result,Nat.add_zero] at e f a b
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega

theorem alternatives (p) (i : Fin 5) (pos : 2 ≤ n) :
    Span.Quiet (Reveal.graphOf 5 (p+1) (.lam (collect (tests p i)))) ∧
    (Typable n (program (p+1) (tests p i)) ↔ p+3 ≤ n ∨ i = 4) := by
  refine ⟨quiet p i,?_,?_⟩
  · intro d
    by_cases l : n ≤ p+2
    · exact .inr (onlyFresh (readOff l d))
    · exact .inl (by omega)
  · rintro (l | rfl)
    · exact upper pos (.inl l)
    exact (LastInput.exact pos (by
      intro t ht
      cases List.mem_singleton.mp ht
      exact ⟨.slot,.slot⟩)).mpr (.inr (fresh p).quiet)

end FrontierResearch.LastInput
