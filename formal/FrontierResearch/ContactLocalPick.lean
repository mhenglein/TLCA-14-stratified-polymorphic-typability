import FrontierResearch.ContactLocal

namespace FrontierResearch.Contact.Local
open Walk

theorem erase_append (s t : Tagged) : erase (s ++ t) = erase s ++ erase t :=
  List.map_append

theorem erase_moved (s : Tagged) : erase (moved s) = (erase s).map move := by
  simp [erase,moved,Function.comp_def]

theorem erase_tag (j : Nat) (s : Board) : erase (tag j s) = s := by simp [erase,tag,Function.comp_def]

def forget (e : Demand) : Event := (e.1.1,erase e.2.1,e.2.2)

theorem eraseFind (pre s : Tagged) :
    (find pre s).map forget = scanBoard (erase pre) (erase s) := by
  induction s generalizing pre with
  | nil => rfl
  | cons a s ih =>
    change _ = scanBoard (erase pre) (a.1 :: erase s)
    rw [find,scanBoard,erase_append]
    cases triggers (erase pre ++ erase s) a.1 with
    | nil => simp only [ih,erase_append]; rfl
    | cons => simp [forget,erase_append]

theorem finds (e : find pre s = some (a,t,u)) : (pre ++ s).Perm (a :: t) := by
  induction s generalizing pre with
  | nil => contradiction
  | cons b s ih =>
    rw [find] at e
    split at e
    · cases e; exact List.perm_middle
    · simpa using ih e

theorem chosen (e : find [] s = some (a,t,u)) :
    s.Perm (a::t) ∧ Challenge u a.1 (erase t) := by
  have q : pick (erase s) = some (a.1,erase t,u) := by
    rw [← firstEvent_eq]
    exact (eraseFind [] s).symm.trans (by rw [e]; rfl)
  exact ⟨finds e,(selected q).2⟩

theorem still (e : find [] s = none) : pick (erase s) = none := by
  rw [← firstEvent_eq]
  exact (eraseFind [] s).symm.trans (by rw [e]; rfl)

theorem allowed (e : find [] s = some (a,t,u)) (h : b ∈ replies n s (a,t,u)) :
    ∃ r f, Answer n (early n (erase s)) u a.1 (erase t) r f ∧ label a.2 t r = some b := by
  obtain ⟨r,m,g⟩ := List.mem_filterMap.mp h
  obtain ⟨f,p⟩ := actionSound (chosen e).2 m
  exact ⟨r,f,p,g⟩

end FrontierResearch.Contact.Local
