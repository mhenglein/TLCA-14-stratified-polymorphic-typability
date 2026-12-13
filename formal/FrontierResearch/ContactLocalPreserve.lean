import FrontierResearch.ContactLocalFit

namespace FrontierResearch.Contact.Local
open Msg Reply Ty Fixed

theorem respects (ch : Challenge u m (erase t)) (a : Answer n ks u m (erase t) b f)
    (old : Strong n v (m :: erase t)) (eq : w ∘ f = v) (new : Strong n w b)
    (cap : fits v d m) (tail : Within v t) :
    ∃ y, label d t b = some y ∧ Within w y := by
  cases a with
  | meet _ _ r _ _ _ =>
    cases ch with
    | clash h _ =>
      have m1 := bounds old
      have m2 := htPair ((strongCons.mp old).2 _ h).2.2
      simp only [meeting,strongAppend] at new
      obtain ⟨e1,e2⟩ := equalChildren new.1.1.1.1 new.1.1.2 r
      have e (x) : w (up x) = v x := congrFun eq x
      rw [e] at e1 e2
      simp only [fits] at cap
      cases d with
      | zero => omega
      | succ j =>
        rw [labelMeet,grow]
        refine ⟨_,rfl,joinFit.mpr ⟨?_,moveFit eq tail⟩⟩
        simp only [meeting,List.map_append,joinFit,carriersFit,guardFit,twin,List.map_cons,
          List.map_nil,headFit,child,fits,e,and_true,show Within w [] by simp [Within]]
        omega
  | serve | calls =>
    have l := bounds new
    have r := bounds (strongCons.mp new).2
    have e (x) : w (up x) = v x := congrFun eq x
    rw [e] at l r
    simp only [fits] at cap
    cases d with
    | zero => omega
    | succ j =>
      first | rw [labelSend,grow] | rw [labelCopy,grow]
      refine ⟨_,rfl,joinFit.mpr ⟨?_,moveFit eq tail⟩⟩
      simp only [sending,copying,List.map_cons,List.map_append,joinFit,guardFit,
        twin,List.map_nil,headFit,child,fits,e,and_true,show Within w [] by simp [Within]]
      omega
  | absorb =>
    change w = v at eq; subst w
    exact ⟨_,label0 _ _,tail⟩
  | pass | release =>
    change w = v at eq; subst w
    rw [label1]
    exact ⟨_,rfl,headFit.mpr ⟨trivial,tail⟩⟩
  | intercept =>
    change w = v at eq; subst w
    have z := (strongCons.mp (strongCons.mp new).2).1
    simp only [Good,Holds,tableNil,subId] at z
    rw [label2]
    exact ⟨_,rfl,headFit.mpr ⟨trivial,headFit.mpr ⟨⟨cap.2,z ▸ cap.2⟩,tail⟩⟩⟩
  | stars | echo =>
    change w = v at eq; subst w
    rw [label2]
    exact ⟨_,rfl,headFit.mpr ⟨trivial,headFit.mpr ⟨trivial,tail⟩⟩⟩

end FrontierResearch.Contact.Local
