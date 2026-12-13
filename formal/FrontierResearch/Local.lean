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
  p.valid ∧ 0 < p.cost ∧ p.cost ≤ n ∧ p.height ≤ n*(2^n+1)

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

theorem pathHeight {a : Ty} (h : Trim n a) :
    (paths d a).height ≤ (a.level d - 1)*(2^n+1) + a.leading := by
  induction a generalizing d with
  | atom => exact Nat.zero_le _
  | ref => rw [paths]; split <;> exact Nat.zero_le _
  | all a p =>
    rw [paths]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (p (d := d+1) h.2)
  | arr a b l r =>
    rw [paths]
    split
    · exact Nat.zero_le _
    · rename_i e
      let M := max (a.level d) (b.level d)
      have eq : M = M - 1 + 1 := by unfold M; omega
      have left := Nat.mul_le_mul_right (2^n+1) (show a.level d - 1 ≤ M-1 by unfold M; omega)
      have right := Nat.mul_le_mul_right (2^n+1) (show b.level d - 1 ≤ M-1 by unfold M; omega)
      have pl := leadingBound h.1
      have pr := leadingBound h.2
      specialize l (d := d) h.1
      specialize r (d := d) h.2
      have v : (Ty.arr a b).level d - 1 = M-1+1 := by simp [level,forkCost,e]; exact eq
      rw [height,v,Nat.add_mul,Nat.one_mul]
      omega

theorem fits {a : Ty} (h : Trim n a) (p : 0 < a.level d) (k : a.level d ≤ n) :
    small n (paths d a) := by
  refine ⟨pathValid a,by rwa [pathCost],by rwa [pathCost],?_⟩
  have z := pathHeight (d := d) h
  have u := leadingBound h
  have l := Nat.mul_le_mul_right (2^n + 1) (show a.level d - 1 + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at l
  omega

end Pattern
end FrontierResearch
