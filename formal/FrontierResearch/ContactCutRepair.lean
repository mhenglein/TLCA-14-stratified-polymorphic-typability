import FrontierResearch.ContactCutLayers

/-! A cut can leave an unused binder inside a retained branch.
Apply the same pruning operation as in normalization, undoing its
shift of the free names. The spare name z is invisible to the board. -/
namespace FrontierResearch.Contact.Cut
open Ty Fixed

def restore (z : Nat) : Val
  | 0 => .atom z
  | i+1 => .atom i

theorem properRestore (n z : Nat) : Proper n (restore z) := by
  intro i
  cases i <;> exact ⟨True.intro,True.intro⟩

def repair (n z : Nat) (a : Ty) := (prune n some a).sub (restore z)
def shrink (n z : Nat) (L : List Nat) (a : Ty) := repair n z (thin L z a)

theorem shrinkProper (p : Proper n v) : Proper n (shrink n z L ∘ v) :=
  fun i => ⟨subScope (pruneClosed (thinScope (p i).1)) (properRestore n _),
    subTrim (pruned _) (properRestore n _)⟩

theorem repairMass (a : Ty) (s : Slots) :
    mass ((prune n s a).sub (restore z)) = mass a := by
  induction a generalizing s with
  | atom => rfl
  | ref i => rw [prune]; cases s i <;> rfl
  | arr a b l r => rw [prune,sub,mass,mass,l,r]
  | all b ih => rw [prune]; split <;> exact ih _

theorem shrinkMass (a : Ty) (h : L.length ≤ k) :
    mass (shrink n z L a) ≤ 48 ^ k := by
  rw [shrink,repair,repairMass]
  exact thinBound _ h

theorem repairDepth (a : Ty) (s : Slots) (ne : i ≠ z) :
    depth i ((prune n s a).sub (restore z)) = depth i a := by
  induction a generalizing s with
  | atom => rfl
  | ref j =>
    rw [prune]
    cases s j with
    | none => exact if_neg ne
    | some => rfl
  | arr a b l r => rw [prune,sub,depth,depth,l,r]
  | all b ih => rw [prune]; split <;> exact ih _

theorem thinDepth (a : Ty) (ne : i ≠ z) : depth i (thin L z a) ≤ depth i a := by
  induction a with
  | atom | ref => exact Nat.le_refl _
  | all _ ih => exact ih
  | arr a b l r =>
    rw [thin]; split
    · simp only [depth,forkCost]
      split <;> split <;> omega
    · rw [depth,if_neg ne]
      exact Nat.zero_le _

theorem shrinkDepth (a : Ty) (lt : i < z) :
    depth i (shrink n z L a) ≤ depth i a := by
  rw [shrink,repair,repairDepth _ _ (Nat.ne_of_lt lt)]
  exact thinDepth _ (Nat.ne_of_lt lt)

theorem shrinkAway (h : Away ks a) (l : Below ks z) :
    Away ks (shrink n z L a) := by
  intro i m
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (shrinkDepth _ (l _ m)) (Nat.le_of_eq (h _ m)))

theorem shrinkArr (m : mass (.arr a b) ∈ L) :
    shrink n z L (.arr a b) = .arr (shrink n z L a) (shrink n z L b) := by
  rw [shrink,thin,if_pos m]
  rfl

theorem shrinkAll (m : Trim n (.all b)) (h : layers (n-1) b ⊆ L) :
    shrink n z L (.all b) = .all (shrink n z L b) := by
  have e : live n (thin L z b) := by
    rw [live,thinLevel h (Nat.le_trans m.1.2 (by omega))]
    exact decide_eq_true m.1
  rw [shrink,thin,repair,prune,if_pos e,liftSome]
  rfl

theorem shrinkLevel (h : layers (n-1) a ⊆ L) (e : a.level d ≤ n) :
    (shrink n z L a).level d = a.level d := by
  rw [shrink,repair,subLevel _ (properRestore n _),pruneLevel _ (Links.self _),thinLevel h (Nat.le_trans e (by omega))]

theorem shrinkLeading (m : Trim n a) (h : layers (n-1) a ⊆ L) :
    (shrink n z L a).leading = a.leading := by
  induction a with
  | atom | ref => rfl
  | arr => rw [shrink,thin]; split <;> rfl
  | all _ ih => rw [shrinkAll m h,leading,leading,ih m.2 h]

theorem shrinkOpen (c : Closed u) (h : layers (n-1) b ⊆ L)
    (g : layers (n-1) (openAt u 0 b) ⊆ L) (e : b.level 0 ≤ n) :
    shrink n z L (openAt u 0 b) = openAt (shrink n z L u) 0 (shrink n z L b) := by
  rw [shrink,thinOpen h g (Nat.le_trans e (by omega)),repair,
    pruneOpen _ (Links.self _) (thinScope c),subOpen _ (properRestore n _)]
  rfl

end FrontierResearch.Contact.Cut
