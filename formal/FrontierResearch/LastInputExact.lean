import FrontierResearch.LastInputMiddle

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve

theorem ready {ts : List (Tail m)} {r y x : Fin m} (v : ∀ t ∈ ts, t.ok)
    (q : Pass (p+1) (after p r y x ts)) :
    Ready (p+1) (before p r y x ts) := by
  obtain ⟨h,g,z⟩ := q
  have a := z (.join (.slot r) (.slot y)) (by simp [after,pair])
  have b := z (.join (.slot r) (pad (p+1) (.slot x))) (by simp [after,pair])
  have e : h r = h y + (p+2) := a.2.2 rfl
  have f : h r = (pad (p+1) (.slot x)).lengthAt (p+1) h + (p+2) := b.2.2 rfl
  rw [(padEnough _ _ _ _).2] at f
  have s : h y = h x + (p+1) := by omega
  refine ⟨clear h x y,high g,?_⟩
  intro w hw
  rcases List.mem_append.mp hw with l | j
  · simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl | rfl
    · refine ⟨True.intro,True.intro,fun _ => ?_⟩
      change clear h x y r = clear h x y y + _
      rw [keepHigh (by omega),keepHigh (Nat.le_refl _)]
      exact e
    · refine ⟨True.intro,(padEnough _ _ _ _).1,fun _ => ?_⟩
      change clear h x y r = _
      rw [keepHigh (by omega),(padEnough _ _ _ _).2,keepLow (Nat.le_refl _)]
      exact f
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp j
  have z' (u) (l : u ∈ t.split y x) :=
    z u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,w,l⟩))
  exact tailReady s (v t w) (z' _ List.mem_cons_self) (z' _ (by simp [Tail.split]))

/-- An untyped test. Keep both calls to r. For each long call
of y, check only its first input at y and its last input at x. -/
theorem exact {ts : List (Tail m)} {r y x : Fin m} (pos : 2 ≤ n) (v : ∀ t ∈ ts, t.ok) :
    Typable n (program (p+1) (before p r y x ts)) ↔
      p+3 ≤ n ∨ Span.Quiet (graph (p+1) (after p r y x ts)) := by
  constructor
  · intro h
    by_cases l : n ≤ p+2
    · exact .inr (readOff l h).quiet
    · exact .inl (by omega)
  · rintro (l | q)
    · exact upper pos (.inl l)
    obtain ⟨h,g,z,_⟩ := lengths q (p+1) 0
    exact upper pos (.inr (ready v ⟨h,g,fun _ e =>
      ofLinks fun i j d a => z i j d ⟨_,e,a⟩⟩))

theorem equivalent {ts : List (Tail m)} {r y x : Fin m} (pos : 2 ≤ n) (v : ∀ t ∈ ts, t.ok) :
    Typable n (program (p+1) (before p r y x ts)) ↔
    Typable n (program (p+1) (after p r y x ts)) :=
  (LastInput.exact pos v).trans (nested pos (fun _ e => nestedList v e)).symm

end FrontierResearch.LastInput
