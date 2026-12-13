import FrontierResearch.Layout
import FrontierResearch.Blocks

namespace FrontierResearch
open Layout Ty

/-- The branching pattern of a finite set of marked paths.
A blank subtree has no data below it. -/
inductive Pattern where
  | blank
  | pin
  | branch (l r : Pattern)
  | unary (p : Pattern)
  deriving DecidableEq

namespace Pattern
def height : Pattern → Nat
  | .blank | .pin => 0
  | .branch l r => max l.height r.height + 1
  | .unary p => p.height + 1

def cost : Pattern → Nat
  | .blank => 0
  | .pin => 1
  | .branch l r => forkCost l.cost r.cost
  | .unary p => p.cost

def valid : Pattern → Prop
  | .blank | .pin => True
  | .branch l r => l.valid ∧ r.valid ∧ max l.cost r.cost ≠ 0
  | .unary p => p.valid ∧ p.cost ≠ 0

def small (n : Nat) (p : Pattern) :=
  p.valid ∧ 0 < p.cost ∧ p.cost ≤ n ∧ p.height ≤ pathLimit n

/-- Every split or join uses one such layout. The three boundary vertices
are the common target u and the two ends c and b of the path comparison. -/
def place {X : Type} (g : Guard) (d : Nat) (u c b : X) : Pattern → Layout X
  | .blank => tie c b ⊗ₗ test g c
  | .pin => tag c (.ref d) ⊗ₗ tie b u
  | .unary p => hide (hide (
      tag (some (some c)) (.box (some none)) ⊗ₗ tag (some (some b)) (.box none) ⊗ₗ
      place g.down (d+1) (some (some u)) (some none) none p))
  | .branch l r => hide (hide (hide (hide (
      tag (some (some (some (some c)))) (.fork (some (some (some none))) (some none)) ⊗ₗ
      tag (some (some (some (some b)))) (.fork (some (some none)) none) ⊗ₗ
      place g d (some (some (some (some u)))) (some (some (some none))) (some (some none)) l ⊗ₗ
      place g d (some (some (some (some u)))) (some none) none r))))

variable {X : Type} {f : X → Ty} {u c b : X}

theorem read (v : valid p) (h : (place g d u c b p).Real f) :
    Trace (f u) g d p.cost (f c) (f b) := by
  induction p generalizing X g d with
  | blank =>
    simp only [place, realPair, realTie, realTest] at h
    rw [← h.1]; exact .skip h.2
  | pin =>
    simp only [place,realPair,realTag,Tag.read,realTie] at h
    rw [h.1,h.2]; exact .hit
  | unary p i =>
    simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some] at h
    obtain ⟨s,t,e,k,a⟩ := h
    rw [e,k]
    exact .box (i v.1 a) v.2
  | branch l r i j =>
    simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some] at h
    obtain ⟨s,t,w,y,e,k,a,z⟩ := h
    rw [e,k]
    exact .fork (i v.1 a) (j v.2.1 z) v.2.2

/-- Reading a marked path only visits strict prefixes of hits. -/
def paths (d : Nat) : Ty → Pattern
  | .ref i => if d = i then .pin else .blank
  | .atom _ => .blank
  | .arr a b => if max (a.level d) (b.level d) = 0 then .blank
      else .branch (paths d a) (paths d b)
  | .all a => if a.level (d+1) = 0 then .blank else .unary (paths (d+1) a)

theorem pathCost (a : Ty) : (paths d a).cost = a.level d := by
  induction a generalizing d with
  | atom => rfl
  | ref i => by_cases h : d = i <;> simp [paths,h,cost,level]
  | arr _ _ l r =>
    rw [paths]
    split
    · rename_i z; simp [cost,level,forkCost,z]
    · rw [cost, l, r, level]
  | all _ i =>
    rw [paths]
    split
    · rename_i z; simp [cost,level,z]
    · exact i

theorem pathValid (a : Ty) : valid (paths d a) := by
  induction a generalizing d with
  | atom => trivial
  | ref => rw [paths]; split <;> trivial
  | arr a b l r =>
    rw [paths]
    split
    · trivial
    · rename_i e; exact ⟨l,r,by rw [pathCost,pathCost]; exact e⟩
  | all a p =>
    rw [paths]
    split
    · trivial
    · rename_i e; exact ⟨p,by rw [pathCost]; exact e⟩

theorem pathBlank {a : Ty} (h : a.level d = 0) : paths d a = .blank := by
  cases a with
  | atom => rfl
  | ref => simp [level] at h; simp [paths,h]
  | all => simp only [level] at h; simp [paths,h]
  | arr =>
    simp only [level,forkCost] at h
    split at h
    · rename_i e; rw [paths,if_pos e]
    · omega

/-- Keep the shallow references in the budget. A unary edge consumes
one. At a fork only the off-path branch adds a new allowance. -/
theorem pathRoom {a : Ty} (h : Trim n a) (p : 0 < a.level d) :
    (paths d a).height + room 0 n a ≤
      (a.level d - 1) * (blockLimit (n-1) + 1) + 1 := by
  induction a generalizing d with
  | atom => cases p
  | ref =>
    rw [paths,room]
    split <;> split <;> simp [height] <;> omega
  | all a l =>
    have pos : 0 < a.level (d+1) := p
    have spent := spend a h.1.1 h.1.2
    specialize l h.2 pos
    rw [paths, if_neg (Nat.ne_of_gt pos),height,room,level]
    omega
  | arr a b l r =>
    let M := max (a.level d) (b.level d)
    have e : max (a.level d) (b.level d) ≠ 0 := by
      intro eq
      simp [level,forkCost,eq] at p
    have eq : (Ty.arr a b).level d - 1 = (M-1)+1 := by
      simp [level,forkCost,e,M]; omega
    have left := Nat.mul_le_mul_right (blockLimit (n-1)+1)
      (show a.level d - 1 ≤ M-1 by unfold M; omega)
    have right := Nat.mul_le_mul_right (blockLimit (n-1)+1)
      (show b.level d - 1 ≤ M-1 by unfold M; omega)
    have capA := space a 0 (n-1)
    have capB := space b 0 (n-1)
    have keepA := roomBudget (d := 0) a (Nat.sub_le n 1)
    have keepB := roomBudget (d := 0) b (Nat.sub_le n 1)
    rw [paths,if_neg e,height,room,eq,Nat.add_mul,Nat.one_mul]
    by_cases al : 0 < a.level d
    · specialize l h.1 al
      by_cases bl : 0 < b.level d
      · specialize r h.2 bl
        omega
      · have z : (paths d b).height = 0 := by
          rw [pathBlank (by omega)]; rfl
        omega
    · specialize r h.2 (show 0 < b.level d by omega)
      have z : (paths d a).height = 0 := by
        rw [pathBlank (by omega)]; rfl
      omega

theorem pathHeight {a : Ty} (h : Trim n a) (p : 0 < a.level d) (k : a.level d ≤ n) :
    (paths d a).height ≤ pathLimit n := by
  have z := pathRoom h p
  have r := roomPositive a p k
  have l := Nat.mul_le_mul_right (blockLimit (n-1)+1) (Nat.sub_le_sub_right k 1)
  unfold pathLimit
  omega

theorem fits {a : Ty} (h : Trim n a) (p : 0 < a.level d) (k : a.level d ≤ n) :
    small n (paths d a) :=
  ⟨pathValid a,by rwa [pathCost],by rwa [pathCost],pathHeight h p k⟩

end Pattern
end FrontierResearch
