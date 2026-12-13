import FrontierResearch.Normalize
namespace FrontierResearch

/-- Path bound for the separate colouring criterion.
Only the block size belongs to the untyped machine input.
-/

def pathLimit (n : Nat) := (n-1) * (blockLimit (n-1) + 1)

end FrontierResearch
namespace FrontierResearch.Ty

def leading : Ty → Nat
  | .all a => leading a + 1
  | _ => 0

/-- Available shallow references. Ignore the first d enclosing binders. -/
def room (d : Nat) (n : Nat) : Ty → Nat
  | .atom _ => 0
  | .ref i => if d ≤ i ∧ 0 < n then 1 else 0
  | .all b => room (d+1) n b
  | .arr a b => room d (n-1) a + room d (n-1) b

theorem roomZero (a : Ty) : room d 0 a = 0 := by
  induction a generalizing d with
  | atom => rfl
  | ref => simp [room]
  | all _ i => exact i
  | arr _ _ l r => simp [room,l,r]

theorem space (a : Ty) (d n : Nat) : room d n a ≤ blockLimit n := by
  induction a generalizing d n with
  | atom => exact Nat.zero_le _
  | ref =>
    cases n with
    | zero => rw [roomZero]; exact Nat.zero_le _
    | succ n =>
      rw [room]; split
      · exact Nat.two_pow_pos _
      · exact Nat.zero_le _
  | all _ i => exact i _ _
  | arr a b l r =>
    cases n with
    | zero => rw [roomZero]; exact Nat.zero_le _
    | succ n =>
      cases n with
      | zero => simp [room,roomZero,blockLimit]
      | succ n =>
        rw [room,blockLimit,Nat.pow_succ,Nat.mul_two]
        exact Nat.add_le_add (l d (n+1)) (r d (n+1))

theorem roomBudget (a : Ty) (le : n ≤ m) : room d n a ≤ room d m a := by
  induction a generalizing d n m with
  | atom => exact Nat.le_refl _
  | ref => simp only [room]; split <;> split <;> omega
  | all _ p => exact p le
  | arr _ _ l r =>
    exact Nat.add_le_add (l (Nat.sub_le_sub_right le 1)) (r (Nat.sub_le_sub_right le 1))

theorem roomMono (a : Ty) : room (d+1) n a ≤ room d n a := by
  induction a generalizing d n with
  | atom => exact Nat.le_refl _
  | ref => simp only [room]; split <;> split <;> omega
  | all _ i => exact i (d := d+1)
  | arr _ _ l r => exact Nat.add_le_add l r

theorem spend (a : Ty) (h : 0 < a.level d) (le : a.level d ≤ n) :
    room (d+1) n a < room d n a := by
  induction a generalizing d n with
  | atom => cases h
  | ref i =>
    by_cases e : d = i
    · subst i; simp [level] at le; simp [room,show 0 < n from le]
    · simp [level,e] at h
  | all _ i => exact i (d := d+1) h le
  | arr a b i j =>
    simp only [level,forkCost] at h le
    split at h <;> try omega
    rename_i ne
    rw [if_neg ne] at le
    rw [room,room]
    by_cases e : 0 < a.level d
    · exact Nat.add_lt_add_of_lt_of_le (i e (n := n-1) (by omega)) (roomMono b)
    · exact Nat.add_lt_add_of_le_of_lt (roomMono a) (j (d := d) (n := n-1) (by omega) (by omega))

theorem roomPositive (a : Ty) (p : 0 < a.level d) (k : a.level d ≤ n) : 0 < room 0 n a := by
  have l : ∀ i, room i n a ≤ room 0 n a := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i h => exact Nat.le_trans (roomMono a) h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (spend a p k) (l d))

theorem leadingRoom {a : Ty} (h : Trim n a) :
    a.leading + room 0 n a ≤ blockLimit n := by
  induction a with
  | atom | ref | arr => simp only [leading, Nat.zero_add]; exact space _ _ _
  | all b p =>
    have l := p h.2
    have t := spend b h.1.1 h.1.2
    rw [leading,room]; omega

theorem leadingBound {a : Ty} (h : Trim n a) : a.leading ≤ blockLimit n :=
  Nat.le_trans (Nat.le_add_right _ _) (leadingRoom h)

theorem Trim.openAt {a : Ty} (h : Trim n a) (c : Closed u) (e : Trim n u) :
    Trim n (Ty.openAt u d a) := by
  induction a generalizing d with
  | atom => trivial
  | ref => rw [Ty.openAt]; split <;> assumption
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all a i =>
    refine ⟨?_,i (d := d+1) h.2⟩
    rw [innerOpen a (Nat.zero_lt_succ _) c]
    exact h.1

theorem Trim.close {a : Ty} (h : Trim n a) : Trim n (a.close x d) := by
  induction a generalizing d with
  | atom => rw [Ty.close]; split <;> trivial
  | ref => trivial
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all a i =>
    refine ⟨?_,i (d := d+1) h.2⟩
    rw [innerClose a (Nat.zero_lt_succ _)]
    exact h.1

theorem leadingClose (a : Ty) : (a.close x d).leading = a.leading := by
  induction a generalizing d with
  | atom => rw [close]; split <;> rfl
  | all _ p => rw [close,leading,leading,p]
  | ref | arr => rfl

/-- A used intervening binder rules out a single reference to an outer one. -/
theorem leadingOpen {a : Ty} (h : Trim n a) (ne : a ≠ .ref d) :
    (openAt u d a).leading = a.leading := by
  induction a generalizing d with
  | atom | arr => rfl
  | ref i => have e : d ≠ i := by intro e; apply ne; rw [e]
             simp [openAt,e]
  | all b p =>
    rw [openAt,leading,leading,p h.2]
    intro q
    subst b
    have k := h.1.1
    simp [level] at k

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

def TrimEnv (n : Nat) (Γ : List Ty) := ∀ a ∈ Γ, Trim n a

theorem Reduced.trim (h : Reduced n Γ t a q) (g : TrimEnv n Γ) : Trim n a := by
  induction h with
  | var e => exact g _ (List.mem_of_getElem? e)
  | lam _ m _ p => exact ⟨m,p (by simp [TrimEnv,m]; exact g)⟩
  | app _ _ p _ => exact (p g).2
  | gen _ c _ i => exact ⟨of_decide_eq_true c, (i g).close⟩
  | inst _ _ c e i => exact (i g).2.openAt c e

end FrontierResearch
