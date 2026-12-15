import FrontierResearch.CopiesGraph

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem shiftOK (h : Scoped d t) : Scoped (d+1) t.shift :=
  h.ren (fun _ e => Nat.succ_lt_succ e)

theorem projectionOK (k d : Nat) : Scoped d (first k) := by
  have h := (Silent.firstScoped k).ren (k := d) (ρ := id) (by simp)
  rwa [renId] at h

theorem gateOK (k : Nat) (x : Scoped d u) (y : Scoped d v) : Scoped d (gate k u v) :=
  ⟨⟨shiftOK (Hidden.scopedTrail k (t := .app (.var 0) u.shift)
    ⟨Nat.zero_lt_succ _,shiftOK x⟩),Nat.zero_lt_succ _,shiftOK y⟩,projectionOK k d⟩

theorem readOK (k : Nat) (l : i < d) (r : o < d) : Scoped d (read k o i) :=
  Hidden.scopedTrail k ⟨l,r⟩

theorem testOK (t : Term) (h : Scoped (d+1) t) : Scoped d (testFn t) :=
  ⟨shiftOK (t := ident) (Nat.zero_lt_succ _),h⟩

theorem probeOK (k : Nat) (l : i < d) (r : o < d) (h : Scoped d t) : Scoped d (probe k o i t) :=
  ⟨gateOK k (readOK k l r) (testOK _ ⟨Nat.zero_lt_succ _,shiftOK h⟩),Nat.zero_lt_succ _⟩

theorem outerOK (l : i < d) (h : Scoped (d+1) t) : Scoped d (outer i t) := ⟨l,testOK _ h⟩

theorem innerOK (l : i < d) (r : o < d) (h : Scoped (d+1) t) : Scoped d (inner k o i t) :=
  ⟨readOK k l r,shiftOK (t := .var 0) (Nat.zero_lt_succ _),h⟩

theorem checksOK (k : Nat) (i : Fin m) :
    ∀ t ∈ checks k m i.val, Scoped (m+1) t := by
  have l := Nat.lt_succ_of_lt i.isLt
  have r := Nat.lt_succ_self m
  simp [checks]
  exact ⟨outerOK l ⟨Nat.zero_lt_succ _,Nat.succ_lt_succ r⟩,
    probeOK k l r l,probeOK k l r (Nat.succ_lt_succ l)⟩

theorem emitOK (k : Nat) (c : Clause (Fin m)) : Scoped (m+1) (emit k c) := by
  cases c with
  | exclude i j =>
    apply outerOK (by omega)
    apply outerOK (by omega)
    apply gateOK <;> simp only [Scoped] <;> omega
  | require i j =>
    apply innerOK (by omega) (by omega)
    apply innerOK (by omega) (by omega)
    apply gateOK <;> simp only [Scoped] <;> omega
  | branch i j r =>
    apply innerOK (by omega) (by omega)
    apply innerOK (by omega) (by omega)
    refine ⟨gateOK _ (readOK _ (by omega) (by omega)) (testOK _ ?_),Nat.zero_lt_succ _⟩
    refine ⟨shiftOK (t := .app (.var 0) (.var 2)) ?_,?_⟩ <;> simp only [Scoped] <;> omega

theorem rowOK (ts : List Term) (h : ∀ t ∈ ts, Scoped d t) : Scoped d (row ts) := by
  change Scoped (d+1) (ts.foldr (fun t f => .app f t.shift) (.var 0))
  induction ts with
  | nil => exact Nat.zero_lt_succ _
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    exact ⟨ih h.2,shiftOK h.1⟩

theorem programClosed (k : Nat) (cs : List (Clause (Fin m))) : Scoped 0 (program k cs) := by
  apply Word.giveScoped (b := 1) (r := m) (u := fun _ => first k)
    (t := wrap m (row (entries k cs)))
  · apply Word.wrapped
    rw [Nat.add_comm]
    apply rowOK
    rw [entries,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
    exact ⟨fun i _ => checksOK k i,fun c _ => emitOK k c⟩
  · exact fun _ _ => projectionOK k _

theorem graphClosed (n : Nat) (es : List (Fin m × Fin m)) :
    Scoped 0 (graphTerm n es) := programClosed _ _

end FrontierResearch.Copies
