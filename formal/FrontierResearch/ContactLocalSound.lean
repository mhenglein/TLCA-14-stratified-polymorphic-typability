import FrontierResearch.ContactLocalRun
import FrontierResearch.ContactAddressInit
import FrontierResearch.ContactInspect

namespace FrontierResearch.Contact.Local
open Trial Walk

theorem erasedWin (h : Hit (Local.next n) k s) : Finishes n [] (erase s) := by
  induction h with
  | @stop s _ e =>
    rw [Local.next] at e
    split at e
    · rename_i q
      split at e
      · rename_i a
        apply Finishes.done (resting (readySafe a) ?_)
        rintro ⟨m,b,u,p,c⟩
        exact silent (still q) p c
      · contradiction
    · contradiction
  | @step s ys _ _ e m _ ih =>
    rw [Local.next] at e
    cases a : find [] s with
    | none => simp only [a] at e; split at e <;> cases e; contradiction
    | some y =>
      obtain ⟨⟨u,d⟩,t,k⟩ := y
      rw [a] at e; cases e
      obtain ⟨_,_,ans,l⟩ := allowed a m
      rw [labelErase l] at ih
      obtain ⟨p,ch⟩ := chosen a
      exact .contact (p.map Prod.fst) ch (lotSize _ _) ans ih

theorem sound (pos : 1 ≤ n) (a : decideTerm n t = true) : Typable n t := by
  unfold decideTerm at a
  split at a
  · contradiction
  · rename_i h
    have p := erasedWin (won a)
    rw [Local.start,erase_tag] at p
    exact May.sound pos (back h p)

end FrontierResearch.Contact.Local
