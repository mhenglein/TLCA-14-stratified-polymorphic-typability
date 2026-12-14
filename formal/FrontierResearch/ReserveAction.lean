import FrontierResearch.ReserveCopy

namespace FrontierResearch.Reserve
open Span Span.Tree

/-- Two possible head contractions on a tree. We allow the second
one at any slot, regardless of which leaves were supplied previously. -/
inductive Act (k : Nat) : Tree m → Tree m → Prop where
  | drop : Act k (.join (.later f) a) f
  | take : Act k (.join (.slot i) a) (pad k a)
  | fn : Act k f g → Act k (.join f a) (.join g a)
  | arg : Act k a b → Act k (.join f a) (.join f b)
  | later : Act k t w → Act k (.later t) (.later w)

theorem forward (p : Good k h t d) (s : Act k t w) :
    (∃ j, d ≤ j ∧ Good k h w j) ∧ height h w = height h t := by
  induction p generalizing w with
  | slot => cases s
  | later _ ih =>
    cases s with
    | later r =>
      obtain ⟨⟨_,l,q⟩,z⟩ := ih r
      exact ⟨⟨_,Nat.succ_le_succ l,.later q⟩,congrArg Nat.succ z⟩
  | call x e ih =>
    cases s with
    | take =>
      refine ⟨⟨_,Nat.le_add_left _ _,padded x k⟩,?_⟩
      rw [padHeight,height,height,e,← Nat.add_assoc,Nat.succ_sub_one]
    | fn r => cases r
    | arg r =>
      obtain ⟨⟨_,_,q⟩,z⟩ := ih r
      exact ⟨⟨_,Nat.le_refl _,.call q (by rw [z,e])⟩,rfl⟩
  | skip f a x y =>
    cases s with
    | take => cases f
    | drop =>
      cases f with
      | later v => exact ⟨⟨_,Nat.le_refl _,v⟩,by rw [height,height,Nat.succ_sub_one]⟩
    | fn r =>
      obtain ⟨⟨j,l,q⟩,z⟩ := x r
      cases j with
      | zero => omega
      | succ j => exact ⟨⟨j,Nat.le_of_succ_le_succ l,.skip q a⟩,by rw [height,height,z]⟩
    | arg r =>
      obtain ⟨⟨_,_,q⟩,_⟩ := y r
      exact ⟨⟨_,Nat.le_refl _,.skip f q⟩,rfl⟩

end FrontierResearch.Reserve
