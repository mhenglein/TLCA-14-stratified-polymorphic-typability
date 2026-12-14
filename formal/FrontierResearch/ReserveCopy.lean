import FrontierResearch.ReserveCount

namespace FrontierResearch.Reserve
open Span Span.Tree Skip

theorem donor (p : Good k h t d) (z : Change i a b t w) :
    (∃ j, Good k h a j) ∧ h i = height h a + (k+1) := by
  induction p generalizing w with
  | slot => cases z
  | later _ ih => cases z with | under r => exact ih r
  | call x e ih =>
    cases z with
    | here => exact ⟨⟨_,x⟩,e⟩
    | fn r => cases r
    | arg r => exact ih r
  | skip f _ u v =>
    cases z with
    | here => cases f
    | fn r => exact u r
    | arg r => exact v r

/-- The actual number of pending inputs can change. The guaranteed
count and the output height do not. -/
theorem copy (p : Good k h t d) (z : Change i a b t w)
    (q : Good k h b j) (e : h i = height h b + (k+1)) :
    Good k h w d ∧ height h w = height h t := by
  induction p generalizing w with
  | slot => cases z
  | later _ ih =>
    cases z with
    | under r =>
      obtain ⟨v,y⟩ := ih r
      exact ⟨.later v,congrArg Nat.succ y⟩
  | call _ x ih =>
    cases z with
    | here => exact ⟨.call q e,rfl⟩
    | fn r => cases r
    | arg r =>
      obtain ⟨v,y⟩ := ih r
      exact ⟨.call v (by rw [y,x]),rfl⟩
  | skip f g u v =>
    cases z with
    | here => cases f
    | fn r =>
      obtain ⟨j,y⟩ := u r
      exact ⟨.skip j g,by rw [height,height,y]⟩
    | arg r => exact ⟨.skip f (v r).1,rfl⟩

end FrontierResearch.Reserve
