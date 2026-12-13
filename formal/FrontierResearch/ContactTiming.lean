import FrontierResearch.ContactWalkExact
import FrontierResearch.ContactTight

namespace FrontierResearch.Contact.Timing
open Ty Fixed Msg Reply Job Walk

/-- Only calls, transmissions and probes are possible before the first contact. -/
def plain : Msg → Prop
  | post _ (call _ _ _) => True
  | transmit _ _ _ => True
  | probe _ _ _ => True
  | _ => False

def Plain (s : Board) := ∀ m ∈ s, plain m

/-- Probes affect inspection but carry no charge. -/
def point (c d : Nat) : Msg → Nat
  | probe _ _ _ => 0
  | post _ _ => c
  | _ => d

def points (c d : Nat) (s : Board) := (s.map (point c d)).sum

theorem stepPlain (h : Plain s) (a : Step js ks j q s r b) : Plain b := by
  have moved : Plain (s.map move) := by
    intro m q
    obtain ⟨u,p,rfl⟩ := List.mem_map.mp q
    have hu := h _ p
    cases u with
    | post _ v => cases v <;> exact hu
    | _ => exact hu
  have guardOK (is xs : List Nat) : Plain (guard is 0 xs) := by
    simp only [Plain,guard,List.forall_mem_flatMap,List.forall_mem_map,plain,implies_true]
  have add (m : Msg) (s : Board) : Plain (m :: s) ↔ plain m ∧ Plain s := by simp [Plain]
  have join (s t : Board) : Plain (s ++ t) ↔ Plain s ∧ Plain t := by
    simp only [Plain,List.forall_mem_append]
  cases a <;> simp only [add,join,protect,plain,moved,guardOK,and_self]

theorem pointsMapMove : points c r (s.map move) = points c r s := by
  have e : point c r ∘ move = point c r := by
    funext m
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [points,e]

theorem pointsAppend : points c r (s ++ t) = points c r s + points c r t := by simp [points]

theorem pointsGuard : points c r (guard ks d xs) = 0 := by
  have row (i : Nat) : points c r (xs.map (probe i d)) = 0 := by
    induction xs <;> simp_all [points,point]
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    change points c r (xs.map (probe i d) ++ guard ks d xs) = 0
    rw [pointsAppend,row,ih]

theorem pointsProtect : points c r (protect js e s) = points c r s := by
  rw [protect,pointsAppend,pointsGuard,pointsMapMove,Nat.zero_add]

theorem pointsCons : points c r (m :: s) = point c r m + points c r s := by simp [points]

def jobBill (c d : Nat) : Job → Nat
  | Job.run _ t _ => bill c d t

def pending (c d : Nat) (q : List Job) := (q.map (jobBill c d)).sum

theorem pendingCons : pending c d (j :: q) = jobBill c d j + pending c d q := by
  simp [pending]

theorem pendingPush : pending c d (push q) = pending c d q := by
  have e : jobBill c d ∘ shift up = jobBill c d := by funext j; cases j; rfl
  simp [pending,push,e]

/-- Each syntax job transfers its exact price to the board and its children. -/
theorem stepBound (a : Step js ks j q s r b) (c d : Nat) :
    points c d b + pending c d r = points c d s + pending c d (j :: q) := by
  cases a with
  | @apply f _ _ _ _ _ e =>
    cases f <;> simp only [HeadOpen,pointsCons,pointsProtect,pointsAppend,pointsGuard,
      pendingCons,pendingPush,jobBill,bill,point] at * <;> omega
  | _ =>
    simp only [pointsCons,pointsProtect,pendingCons,pendingPush,jobBill,bill,point] <;> omega

theorem costMem (h : m ∈ s) : fee v m ≤ cost v s :=
  sumBound (List.mem_map_of_mem (f := fee v) h)

theorem endsMass (h : Strong n v s) :
    ∀ {k x}, mass (v x) < k → Walk.ends s k x = true := by
  intro k
  induction k with
  | zero => intro x z; omega
  | succ k ih =>
    intro x z
    rw [Walk.ends,List.all_eq_true]
    intro u q
    cases u with
    | star | token => rfl
    | call ks a b =>
      have e := h (post x (call ks a b)) (Walk.posted.mp q)
      simp only [Good] at e
      have pm := pairMass e.2.2
      have pa := positive (v a)
      have pb := positive (v b)
      apply Bool.and_eq_true_iff.mpr
      exact ⟨ih (by omega),ih (by omega)⟩

theorem pathsByCost (h : Strong n v s) (hc : cost v s < k) :
    ∀ x, Walk.ends s k x = true := by
  intro x
  by_cases call : ∃ ks a b, post x (call ks a b) ∈ s
  · obtain ⟨ks,a,b,q⟩ := call
    have e := costMem (v := v) q
    simp only [fee] at e
    exact endsMass h (Nat.lt_of_le_of_lt e hc)
  · cases k with
    | zero => omega
    | succ k =>
      rw [Walk.ends,List.all_eq_true]
      intro u q
      cases u with
      | call ks a b => exact (call ⟨ks,a,b,Walk.posted.mp q⟩).elim
      | token | star => rfl

theorem readyPaths (safe : Safe s) (paths : ∀ x, Walk.ends s k x = true) :
    Walk.ready s k = true := by
  apply List.all_eq_true.mpr
  intro m q
  cases m with
  | post x u => exact paths x
  | probe i d x => exact Walk.enoughProbe (paths x) (safe.probes q)
  | transmit | replay => rfl

theorem stepMoved (a : Step js ks j q s r b) (h : m ∈ s) : move m ∈ b := by
  have old := List.mem_map_of_mem (f := move) h
  cases a <;> simp only [protect,List.mem_cons,List.mem_append] <;> simp [old]

/-- Every old call is still present. Spend the extra inspection unit
available before the job, and follow both renamed children. -/
theorem endsBack (st : Step js ks j q s r b) (e : Walk.ends b k (up x) = true) :
    Walk.ends s (k+1) x = true := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    rw [Walk.ends,List.all_eq_true] at e ⊢
    intro u q
    cases u with
    | token | star => rfl
    | call ks a c =>
      have moved := stepMoved st (Walk.posted.mp q)
      have both := Bool.and_eq_true_iff.mp (e _ (Walk.posted.mpr moved))
      exact Bool.and_eq_true_iff.mpr ⟨ih both.1,ih both.2⟩

/-- One more unit than the charge suffices both to find a reply path
and to inspect every board on it, including the last. -/
theorem contacts (pos : 1 ≤ n) (k : Nat) (hc : cost v s < k)
    (p : Proper n v) (h : Strong n v s) :
    Walk.run n k [] s = true ∧ ∀ x, Walk.ends s k x = true := by
  induction k generalizing v s with
  | zero => omega
  | succ k ih =>
    have paths := pathsByCost h hc
    refine ⟨?_,paths⟩
    rw [Walk.run,Bool.and_eq_true]
    refine ⟨readyPaths (h.safe p) paths,?_⟩
    cases e : Walk.pick s with
    | none => rfl
    | some y =>
      obtain ⟨m,t,u⟩ := y
      obtain ⟨perm,ch⟩ := Walk.selected e
      obtain ⟨b,f,ans,w,_,pw,hw,lt⟩ := respond pos p h perm ch
      rw [clearCost] at lt
      rw [costPerm perm] at hc
      exact List.any_eq_true.mpr ⟨b,Walk.actionComplete ch ans,(ih (by omega) pw hw).1⟩

end FrontierResearch.Contact.Timing
