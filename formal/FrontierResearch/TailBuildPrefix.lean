import FrontierResearch.TailBuildCost

namespace FrontierResearch.TailDemand
open Ty SpineBound

def Budget (n q : Nat) (b : Ty) := ∀ i, i < q → b.level i ≤ n

theorem Budget.rest (h : Budget n (q+1) b) (c : Closed u) :
    Budget n q (openAt u q b) := by
  intro i l
  rw [innerOpen b l c]
  exact h i (by omega)

theorem pop (w : Deriv n Γ t (bindAll (q+1) b)) (g : Budget n (q+1) b)
    (c : Closed u) : Deriv n Γ t (bindAll q (openAt u q b)) := by
  obtain ⟨e,z⟩ := accessAt (u := u) b q 0
  rw [Nat.zero_add] at e z
  rw [← e]
  exact .inst w (by rw [z]; exact g q (Nat.lt_succ_self q)) c

theorem push (w : ∀ x : Nat, Deriv n Γ t (bindAll q (openAt (.atom x) q b))) :
    Deriv n Γ t (bindAll (q+1) b) := by
  obtain ⟨x,f⟩ := pickFresh (bindAll q b :: Γ)
  obtain ⟨a,g⟩ := List.forall_mem_cons.mp f
  have e := (accessAt (u := .atom x) b q 0).1
  rw [Nat.zero_add] at e
  have d := w x
  rw [← e] at d
  have z := Deriv.gen g d
  rwa [Batch.closeAfterOpen _ a] at z

/-- Fix one chosen input while keeping all the other quantifiers,
including the newly vacuous one. Earlier openings use fresh atoms. -/
theorem fixAt (w : Deriv n Γ t (bindAll q b)) (g : Budget n q b)
    (c : Closed u) (l : i < q) :
    Deriv n Γ t (bindAll q (openAt u i b)) := by
  induction q generalizing b with
  | zero => omega
  | succ q ih =>
    by_cases e : i = q
    · subst i
      have d := pop w g c
      obtain ⟨x,f⟩ := pickFresh (bindAll q (openAt u q b) :: Γ)
      obtain ⟨a,h⟩ := List.forall_mem_cons.mp f
      have v := Deriv.gen h d
      rwa [Ty.noClose a] at v
    apply push
    intro x
    rw [cross b (Ne.symm e) (u := .atom x) True.intro c]
    exact ih (pop w g True.intro) (g.rest True.intro) (by omega)

end FrontierResearch.TailDemand
