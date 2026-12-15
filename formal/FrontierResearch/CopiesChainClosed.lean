import FrontierResearch.CopiesThree
import FrontierResearch.CopiesClosed

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem dummyOK (r : Nat) (h : o < d) : Scoped d (dummy r o) :=
  Word.wrapped (show o+r < d+r by omega)

theorem chainOK (k d : Nat) (cs : List (Fin m)) :
    Scoped (m+d+2) (chain k d cs) := by
  induction cs generalizing d with
  | nil =>
    rw [chain]
    apply gateOK <;> simp [Scoped]
  | cons i is ih =>
    rw [chain]
    refine ⟨gateOK k ?_ ?_,dummyOK k (by omega)⟩
    · simp only [Scoped]; omega
    · exact ⟨shiftOK (t := .var 1) (by simp [Scoped]),ih (d+1)⟩

theorem groupOK (k : Nat) (cs : List (Fin m)) : Scoped (m+1) (groupTest k cs) :=
  ⟨chainOK k 0 cs,dummyOK _ (Nat.lt_succ_self _)⟩

theorem hitClosed (k : Nat) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :
    Scoped 0 (hitTerm k cs es) := by
  apply Word.giveScoped (b := 1) (r := m) (u := fun _ => ident)
    (t := wrap m (row (requests k cs es)))
  · apply Word.wrapped
    rw [Nat.add_comm]
    apply rowOK
    rw [requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
    refine ⟨fun s _ => groupOK _ _,?_⟩
    intro e _
    simp only [conflictTest,Scoped]
    omega
  · exact fun _ _ => Nat.zero_lt_succ _

theorem threeClosed (n : Nat) (es : List (Fin m × Fin m)) :
    Scoped 0 (threeTerm n es) := hitClosed _ _ _

end FrontierResearch.Copies
