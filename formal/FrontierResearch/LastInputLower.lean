import FrontierResearch.LastInputExpose

namespace FrontierResearch.LastInput
open Span Span.Tree Overlap Term Ty Word

/-- All observed trees can be measured simultaneously. -/
theorem together {ts us : List (Tree m)} (le : n ≤ k+1)
    (q : ∀ t ∈ us, Seen n k ts t) (w : Typable n (program k ts)) :
    Pass k us := by
  obtain ⟨Γ,a,_,_,v,b⟩ := unpack (m := m) (u := fun _ => first k) (b := .lam (collect ts)) w
  let h (i : Fin m) := (a i.val).rightLen
  have g : Given n k 0 h (env m a Γ) := by
    intro i
    have d := v.supplier i.isLt
    rw [Overlap.lift,firstRen] at d
    exact ⟨_,lookup i.isLt,d,rfl⟩
  refine ⟨h,g.long v.allClean,?_⟩
  intro t e
  obtain ⟨_,_,d⟩ := common (q t e) v b
  exact (measure le g v.allClean d.forget).1

theorem readOff {ts : List (Tail m)} {r y x : Fin m}
    (l : n ≤ p+2) (w : Typable n (program (p+1) (before p r y x ts))) :
    Pass (p+1) (after p r y x ts) :=
  together l (fun _ e => each l e) w

end FrontierResearch.LastInput
