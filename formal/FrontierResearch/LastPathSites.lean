import FrontierResearch.LastPathRow

namespace FrontierResearch.LastPath
open Term Blot Width Redirect Prefix Hide Used Switch

/-- A call followed by any number of closed arguments can only
supply the original prefix or one of its erasures. -/
def From (j : Nat) (a t : Term) :=
  ∀ {s v}, Thin 1 t s → Source j 1 0 id s v → Thin 1 a v

theorem From.add (r : Row d t) (c : Scoped 0 u) (l : j < d) (q : From j a t) :
    From j a (.app t u) := by
  intro s v h p
  cases p with
  | here p => have := (Row.add r c).len h (line p); omega
  | fn p => cases h with | app f _ => exact q f p
  | arg p => cases h with | app _ x => exact (blocked c x (.source p)).elim
  | body => cases h

theorem From.trailI (r : Row d t) (l : j < d) (q : From j a t) (k : Nat) :
    From j a (trail k t) := by
  induction k generalizing d t with
  | zero => exact q
  | succ k ih =>
    exact ih (.add r (show Scoped 0 ident from Nat.zero_lt_one)) (by omega) (q.add r (show Scoped 0 ident from Nat.zero_lt_one) l)

def call (j : Nat) (x : Term) := Term.app (trail (j+1) (.var 0)) x

def left (j k : Nat) := Term.app (trail k (call j dummy)) ident

theorem inputs (j : Nat) (c : Scoped 0 x) : Row (j+2) (call j x) := by
  have h := Row.var.trailI (j+1)
  rw [Nat.zero_add] at h
  exact .add h c

theorem firstRow (j k : Nat) : Row (j+2+k+1) (left j k) :=
  .add ((inputs j (x := dummy) (Nat.zero_lt_succ _)).trailI k) Nat.zero_lt_one

theorem longSource (j k : Nat) : From (j+1) (call j dummy) (left j k) := by
  have r := inputs j (x := dummy) (Nat.zero_lt_succ _)
  have h : From (j+1) (call j dummy) (call j dummy) := fun e p => r.takeFull e p
  intro s v f q
  exact From.add (r.trailI k) (show Scoped 0 ident from Nat.zero_lt_one) (by omega) (h.trailI r (by omega) k) f q

theorem read (h : Thin 1 (Used.body j k t) s) (p : Source (j+1) 1 0 id s v) :
    Thin 1 (call j dummy) v ∨ Thin 1 (call j (payload t)) v := by
  change Thin 1 (.app (left j k) (call j (payload t))) s at h
  cases p with
  | here p =>
    cases h with
    | hole => cases p
    | app f _ =>
      have q := line p
      cases q with
      | more a => have := (firstRow j k).len f a; omega
  | fn p => cases h with | app f _ => exact .inl (longSource j k f p)
  | arg p =>
    cases h with
    | app _ x => exact .inr ((inputs _ (payloadForm t).1).takeFull x p)
  | body => cases h

/-- In the old rule only the entire long call can be the target. -/
theorem write (h : Thin 1 (Used.body j k t) s) (p : Target (j+1) (k+1) 0 1 v s u) :
    ∃ a, u = .app (fill 1 v (k+1)) a ∧ Thin 1 (call j (payload t)) a := by
  change Thin 1 (.app (left j k) (call j (payload t))) s at h
  cases p with
  | here p =>
    cases h with
    | hole => cases p
    | app f _ =>
      have q := line p
      cases q with
      | more a => have := (firstRow j k).len f a; omega
  | fn p =>
    cases h with
    | app f x =>
      have r := firstRow j k
      rw [show j+2+k+1 = j+1+(k+1)+1 by omega] at r
      rw [r.putFull f p]
      exact ⟨_,rfl,x⟩
  | arg p =>
    cases h with
    | app _ x =>
      have := (inputs j (payloadForm t).1).limit x (.target p)
      omega
  | body => cases h

end FrontierResearch.LastPath
