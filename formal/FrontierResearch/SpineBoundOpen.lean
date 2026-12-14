import FrontierResearch.SpineBoundFields
import FrontierResearch.BatchValue

namespace FrontierResearch.SpineBound
open Ty

theorem snoc (a : Clean (.scope 0) as) (c : Closed u) :
    Clean (.scope 0) (as ++ [u]) := by
  intro y h
  rcases List.mem_append.mp h with e | j
  · exact a y e
  · rwa [List.mem_singleton.mp j]

theorem abstractFields (ca : Clean (.scope 0) as) (cb : Closed b)
    (d : ∀ us : List Ty, us.length = p → Clean (.scope 0) us →
      Deriv n [] f (row as (row us b))) :
    Deriv n [] f (pack as p b) := by
  induction p generalizing as with
  | zero => exact d [] rfl (by simp [Clean])
  | succ p ih =>
    let t := bindAll p (row as (fields (p+1) b))
    let x := t.bound
    have h : Deriv n [] f (openAt (.atom x) 0 t) := by
      rw [show openAt (.atom x) 0 t = _ from (next (u := .atom x) ca cb p).1]
      apply ih (snoc ca (by trivial))
      intro us e c
      rw [concat]
      exact d (.atom x :: us) (by simp [e]) (List.forall_mem_cons.mpr ⟨True.intro,c⟩)
    have g := Deriv.gen (x := x) (by simp [Clean]) h
    rw [Batch.closeAfterOpen _ (freshAbove _ (Nat.le_refl _))] at g
    exact g

theorem openFields (ca : Clean (.scope 0) as) (cb : Closed b)
    (e : as.length + us.length + 1 ≤ n) (c : Clean (.scope 0) us)
    (v : Deriv n Γ f (pack as us.length b)) :
    Deriv n Γ f (row as (row us b)) := by
  induction us generalizing as with
  | nil => exact v
  | cons u us ih =>
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp c
    obtain ⟨eq,lv⟩ := next (u := u) ca cb us.length
    simp only [List.length_cons] at e v
    have w := Deriv.inst v (by rw [lv]; omega) g
    rw [eq] at w
    have a := ih (snoc ca g) (by simp; omega) h w
    rw [concat] at a
    exact a

end FrontierResearch.SpineBound
