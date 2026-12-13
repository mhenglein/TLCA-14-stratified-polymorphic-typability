import FrontierResearch.Uses

namespace FrontierResearch.Ty

/-- Level of a free atom rather than of a bound index. -/
def depth (x : Nat) : Ty → Nat
  | .atom y => if x = y then 1 else 0
  | .ref _ => 0
  | .all b => depth x b
  | .arr a b => forkCost (depth x a) (depth x b)

theorem depthFresh {a : Ty} (h : a.ok (.fresh x)) : depth x a = 0 := by
  induction a with
  | atom i => exact if_neg (show x ≠ i from h)
  | ref => rfl
  | all _ i => exact i h
  | arr a b i j => rw [depth, i h.1, j h.2]; rfl

theorem levelClose (h : a.ok (.scope d)) : (a.close x d).level d = depth x a := by
  induction a generalizing d with
  | atom => simp only [close, depth]; split <;> simp [level]
  | ref i => simp [close, depth, level, Nat.ne_of_gt (show i < d from h)]
  | all _ i => exact i (d := d+1) h
  | arr _ _ p q => rw [close, level, depth, p h.1, q h.2]

theorem depthClose (a : Ty) (e : x ≠ y) : depth x (a.close y d) = depth x a := by
  induction a generalizing d with
  | atom i =>
    by_cases r : y = i
    · subst i; simp [close, depth, e]
    · simp [close, r]
  | ref => rfl
  | all _ i => exact i (d := d+1)
  | arr _ _ p q => rw [close, depth, depth, p, q]

theorem ownClose (a : Ty) : depth x (a.close x d) = 0 := by
  induction a generalizing d with
  | atom i => by_cases e : x = i <;> simp [close, depth, e]
  | ref => rfl
  | arr _ _ p q => simp [close, depth, p, q, forkCost]
  | all _ i => exact i (d := d+1)

theorem depthOpen (a : Ty) : depth x a ≤ depth x (openAt u d a) := by
  induction a generalizing d with
  | atom => exact Nat.le_refl _
  | ref => exact Nat.zero_le _
  | all _ i => exact i (d := d+1)
  | arr _ _ p q =>
    specialize p (d := d)
    specialize q (d := d)
    simp only [openAt, depth, forkCost]
    split <;> split <;> omega

/-- Every atom in the first domain has an occurrence below k arrows. -/
def Returns (k : Nat) (a : Ty) : Prop :=
  ∀ x, depth x a.face ≠ 0 → k < depth x a

theorem Returns.gen (r : Returns k a) (l : Locked n a) (c : Closed a) (le : n ≤ k) :
    Returns k (.all (a.close x 0)) ∧ Locked n (.all (a.close x 0)) := by
  constructor
  · intro y hy
    change depth y (a.close x 0).face ≠ 0 at hy
    rw [faceClose] at hy
    by_cases e : y = x
    · subst y
      exact (hy (ownClose _)).elim
    · rw [depthClose _ e] at hy
      rw [depth, depthClose _ e]
      exact r y hy
  · refine ⟨(lockedClose a).mpr l, fun h => ?_⟩
    rw [levelClose c] at h
    rw [faceClose, levelClose (faceOk c)]
    by_cases q : depth x a.face = 0
    · exact q
    · have := r x q; omega

theorem Returns.inst (r : Returns k (.all b)) (l : Locked n (.all b))
    (cost : b.level 0 ≤ n) (c : Closed u) :
    Returns k (openAt u 0 b) ∧ Locked n (openAt u 0 b) := by
  obtain ⟨s,_,p⟩ := miss b (l.2 cost) c l.1
  refine ⟨fun x hx => ?_, p⟩
  rw [s] at hx
  exact Nat.lt_of_lt_of_le (r x hx) (depthOpen b)

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

/-- Return slot i after ignoring k further arguments. -/
inductive Delay : Nat → Nat → Term → Prop where
  | now : Delay i 0 (.var i)
  | later : Delay (i+1) k t → Delay i (k+1) (.lam t)

def delay (i : Nat) : Nat → Term
  | 0 => .var i
  | k+1 => .lam (delay (i+1) k)

def first (k : Nat) := Term.lam (delay 0 k)

theorem delaySpec (i k : Nat) : Delay i k (delay i k) := by
  induction k generalizing i with
  | zero => exact .now
  | succ _ ih => exact .later (ih _)

theorem Delay.carries (s : Delay i k t) (h : Deriv n Γ t b)
    (e : Γ[i]? = some a) (hx : depth x a ≠ 0) : k < depth x b := by
  induction h generalizing i k with
  | var f => cases s; rw [f] at e; cases e; exact Nat.pos_of_ne_zero hx
  | lam _ _ ih =>
    cases s with
    | later r =>
      have q := ih r (by exact e)
      simp only [depth, forkCost]
      split <;> omega
  | app => cases s
  | @gen y Γ _ b f _ ih =>
    have ne : x ≠ y := by
      intro he
      subst y
      exact hx (depthFresh (f _ (List.mem_of_getElem? e)))
    rw [depth, depthClose _ ne]
    exact ih s e
  | @inst _ _ b _ _ _ _ ih => exact Nat.lt_of_lt_of_le (ih s e) (depthOpen (x := x) b)

theorem firstLocked (h : Deriv n Γ (first k) a) (c : Clean (.scope 0) Γ)
    (le : n ≤ k+1) : Returns (k+1) a ∧ Locked n a := by
  generalize eq : first k = t at h
  induction h with
  | var | app => cases eq
  | lam _ sub =>
    unfold first at eq
    cases eq
    refine ⟨fun x hx => ?_, True.intro⟩
    have q := (delaySpec 0 k).carries sub rfl (x := x) hx
    simp only [depth, forkCost]
    split <;> omega
  | gen _ sub ih =>
    obtain ⟨r,l⟩ := ih c eq
    exact r.gen l (sub.closed c) le
  | inst _ cost cl ih =>
    obtain ⟨r,l⟩ := ih c eq
    exact r.inst l cost cl

theorem projectionBarrier (s : SelfCall 0 t) (le : n ≤ k+1) :
    ¬ Typable n (.app (.lam t) (first k)) := by
  rintro ⟨Γ,_,c,h⟩
  obtain ⟨_,_,f,u⟩ := appParts h
  exact s.demands f c (firstLocked u c le).2

end FrontierResearch
