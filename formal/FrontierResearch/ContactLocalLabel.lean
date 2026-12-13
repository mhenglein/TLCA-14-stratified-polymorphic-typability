import FrontierResearch.ContactLocalPick

namespace FrontierResearch.Contact.Local
open Msg Reply

theorem zipCaps (s : Tagged) : (erase s).zip (s.map Prod.snd) = s := by
  induction s <;> simp_all [erase]

theorem label_append {s t : Tagged} (h : t.map Prod.snd = s.map Prod.snd) (news : Board) :
    label d s (news ++ erase t) = (descend d news).map (· ++ t) := by
  have e : t.length = s.length := by simpa using congrArg List.length h
  have k : (news ++ erase t).length - s.length = news.length := by simp [erase,e]
  simp only [label,k,List.take_left,List.drop_left,← h,zipCaps]

theorem label_same (s : Tagged) (news : Board) :
    label d s (news ++ erase s) = (descend d news).map (· ++ s) :=
  label_append rfl _

theorem label_moved (s : Tagged) (news : Board) :
    label d s (news ++ (erase s).map move) = (descend d news).map (· ++ moved s) := by
  rw [← erase_moved]
  exact label_append (by simp [moved,Function.comp_def]) _

theorem labelErase (h : label d t r = some b) : erase b = r := by
  unfold label at h
  obtain ⟨p,a,rfl⟩ := Option.map_eq_some_iff.mp h
  have front : erase p = r.take (r.length-t.length) := by
    unfold descend at a
    split at a
    all_goals first
      | cases a; exact erase_tag _ _
      | split at a <;> cases a <;> simp [erase,child,Function.comp_def]
  have post : ∀ (xs : Board) (ys : List Nat), xs.length ≤ ys.length →
      erase (xs.zip ys) = xs := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro ys l; cases ys with
      | nil => simp at l
      | cons y ys =>
        change x :: erase (xs.zip ys) = _
        rw [ih _ (by simpa using l)]
  rw [erase_append,front,post _ _ (by simp; omega),List.take_append_drop]

theorem label0 (d : Nat) (s : Tagged) : label d s (erase s) = some s :=
  label_same s []

theorem label1 (a : Msg) (s : Tagged) :
    label d s (a :: erase s) = (descend d [a]).map (· ++ s) :=
  label_same s [a]

theorem label2 (a b : Msg) (s : Tagged) :
    label d s (a :: b :: erase s) = (descend d [a,b]).map (· ++ s) :=
  label_same s [a,b]

def grow (s : Tagged) (news : Board) : Nat → Option Tagged
  | 0 => none
  | j+1 => some (news.map (child j) ++ moved s)

theorem labelMeet :
    label k s (meeting ks is js f g a b c d (erase s)) =
      grow s (meeting ks is js f g a b c d []) k := by
  have e : meeting ks is js f g a b c d (erase s) =
      meeting ks is js f g a b c d [] ++ (erase s).map move := by
    simp [meeting,List.append_assoc]
  rw [e,label_moved]
  cases k <;> rfl

theorem labelSend :
    label k s (sending n ks js x y (erase s)) =
      grow s (sending n ks js x y []) k := by
  have e : sending n ks js x y (erase s) =
      sending n ks js x y [] ++ (erase s).map move := by
    simp [sending,List.append_assoc]
  rw [e,label_moved]
  cases k <;> rfl

theorem labelCopy :
    label k s (copying ks js r x y (erase s)) =
      grow s (copying ks js r x y []) k := by
  have e : copying ks js r x y (erase s) =
      copying ks js r x y [] ++ (erase s).map move := by
    simp [copying,List.append_assoc]
  rw [e,label_moved]
  cases k <;> rfl

end FrontierResearch.Contact.Local
