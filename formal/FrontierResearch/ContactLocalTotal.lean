import FrontierResearch.ContactLocalExact

namespace FrontierResearch.Contact.Local
open Walk Trial

/-- Each job can read all its variables. No assumptions on the board,
order or typability are needed for the launch phase. -/
def housed : Job → Prop
  | .run e t _ => slots t ≤ e.length

theorem enterTotal (h : housed j) (hs : ∀ i ∈ q, housed i) (js ks : List Nat) (s : Board) :
    ∃ r b, enter js ks q s j = some (r,b) ∧ load r < load (j::q) ∧ ∀ i ∈ r, housed i := by
  have tail : ∀ i ∈ push q, housed i := by
    intro i hi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
    have g := hs _ m
    cases j
    simpa only [shift,housed,List.length_map] using g
  obtain ⟨e,t,x⟩ := j
  cases t with
  | var i =>
    have le : i < e.length := h
    refine ⟨_,_,entered.mpr (.var (List.getElem?_eq_getElem le)),?_,tail⟩
    simp [push,loadShift,loadCons,loadJob,nodes]
  | lam b =>
    refine ⟨_,_,entered.mpr .lambda,?_,List.forall_mem_cons.mpr ⟨?_,tail⟩⟩
    · simp only [loadCons,loadJob,nodes,push,loadShift]; omega
    · simp only [housed,slots,env,List.length_cons,List.length_map] at *; omega
  | app f u =>
    have a : slots u ≤ e.length := (Nat.max_le.mp h).2
    have g : slots f ≤ e.length := (Nat.max_le.mp h).1
    by_cases head : HeadOpen f
    · refine ⟨_,_,entered.mpr (.apply head),?_,List.forall_mem_cons.mpr
        ⟨?_,List.forall_mem_cons.mpr ⟨?_,tail⟩⟩⟩
      · simp only [loadCons,loadJob,nodes,push,loadShift]; omega
      · simpa only [housed,env,List.length_map] using g
      · simpa only [housed,env,List.length_map] using a
    · cases f with
      | var | app => exact False.elim (head trivial)
      | lam b =>
        refine ⟨_,_,entered.mpr .beta,?_,List.forall_mem_cons.mpr
          ⟨?_,List.forall_mem_cons.mpr ⟨?_,tail⟩⟩⟩
        · simp only [loadCons,loadJob,nodes,push,loadShift]; omega
        · simpa only [housed,env,List.length_map] using a
        · simp only [housed,env,List.length_cons,List.length_map]
          rw [slots] at g; omega

theorem prepareTotal (enough : load q ≤ k) (h : ∀ j ∈ q, housed j) (n : Nat) (s : Board) :
    ∃ b, prepare n k q s = some b := by
  induction k generalizing q s with
  | zero =>
    cases q with
    | nil => exact ⟨s,rfl⟩
    | cons j q =>
      obtain ⟨_,t,_⟩ := j
      cases t <;> simp only [loadCons,loadJob,nodes] at enough <;> omega
  | succ k ih =>
    cases q with
    | nil => exact ⟨s,rfl⟩
    | cons j q =>
      obtain ⟨r,b,e,lt,hs⟩ := enterTotal (h j List.mem_cons_self)
        (List.forall_mem_cons.mp h).2 (early n s) (late n s) s
      rw [prepare,e]
      exact ih (by omega) hs b

theorem launchTotal (n : Nat) (t : Term) : ∃ s, launch n t = some s :=
  prepareTotal (by simp [load,loadJob,initial]) (by simp [initial,housed]) n []

/-- Every negative input has a finite tree closing all replies. -/
theorem rejectIff (pos : 1 ≤ n) (t : Term) :
    ¬ Typable n t ↔ ∃ s, launch n t = some s ∧ Loss (Local.next n) (start n s) := by
  constructor
  · intro h
    obtain ⟨s,e⟩ := launchTotal n t
    exact ⟨s,e,(failureIff pos e).mpr h⟩
  · rintro ⟨_,e,h⟩
    exact (failureIff pos e).mp h

theorem certificateExact (pos : 1 ≤ n) (t : Term) :
    ¬ Typable n t ↔ ∃ s, launch n t = some s ∧
      ∃ d, check (Local.next n) d (start n s) = true := by
  simp only [certificateIff, rejectIff pos t]

theorem slotControls :
    prepare 2 1 [.run [] (.var 8) 0] [] = none ∧
    (launch 2 (.lam (.var 8))).isSome = true ∧
    (launch 0 (.app (.lam (.var 0)) (.var 1))).isSome = true := by decide

end FrontierResearch.Contact.Local
