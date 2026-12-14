import FrontierResearch.JointSupplyList

namespace FrontierResearch.JointSupply
open MixedLower MixedClose

def size : Expr m → Nat
  | .blank | .slot _ => 1
  | .later t | .check _ _ t => 1 + size t
  | .join f a => 1 + size f + size a
  | .bind a t => 1 + size a + size t

def count : List (Expr m) → Nat
  | [] => 0
  | t :: ts => size t + count ts

/-- Number subexpressions in preorder, argument first at a local
binding. Its body uses the argument root as the new name. -/
def rules (s : Fin m → Nat) (b : Nat) : Expr m → List TailClose.Rule
  | .blank => []
  | .slot i => [⟨s i,b,0,.plain⟩]
  | .later t => ⟨b+1,b,1,.plain⟩ :: rules s (b+1) t
  | .join f a => ⟨b,b+1,1,.result⟩ :: ⟨b+1+size f,b+1,1,.input⟩ ::
      (rules s (b+1) f ++ rules s (b+1+size f) a)
  | .bind a t => ⟨b+1+size a,b,0,.plain⟩ ::
      (rules s (b+1) a ++ rules (push (b+1) s) (b+1+size a) t)

  | .check i j t => ⟨b+1,s i,0,.plain⟩ :: ⟨s j,b,0,.plain⟩ :: rules s (b+1) t

def forest (b : Nat) : List (Expr m) → List TailClose.Rule
  | [] => []
  | t :: ts => rules Fin.val b t ++ forest (b+size t) ts

def data (n : Nat) (r : Nat → Nat) (ts : List (Expr m)) : MixedClose.Input :=
  ⟨n,m,r,TailClose.limit (maximum r m) (m+count ts),forest m ts⟩

def test (n : Nat) (r : Nat → Nat) (ts : List (Expr m)) :=
  Pass (data n r ts) (m+count ts)

theorem positive (t : Expr m) : 0 < size t := by
  cases t <;> simp only [size] <;> omega

theorem ranges {s : Fin m → Nat} (t : Expr m) (g : ∀ i, s i < b)
    (z : b + size t ≤ N) : TailClose.Inside 0 N (rules s b t) := by
  induction t generalizing b with
  | blank => simp [rules,TailClose.Inside]
  | slot i =>
    have := g i
    simp only [size] at z
    intro r h
    simp only [rules,List.mem_singleton] at h
    subst r
    exact ⟨by dsimp; omega,by dsimp; omega,Nat.zero_le _⟩
  | later t ih =>
    simp only [size] at z
    have := positive t
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.le_refl _⟩
    · exact ih (s := s) (b := b+1) (fun i => by have := g i; omega) (by omega) _ p
  | join f a x y =>
    simp only [size] at z
    have := positive a
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.le_refl _⟩
    rcases List.mem_cons.mp p with rfl | q
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.le_refl _⟩
    rcases List.mem_append.mp q with u | v
    · exact x (s := s) (b := b+1) (fun i => by have := g i; omega) (by omega) _ u
    · exact y (s := s) (b := b+1+size f) (fun i => by have := g i; omega) (by omega) _ v
  | bind a t x y =>
    simp only [size] at z
    have := positive t
    have := positive a
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.zero_le _⟩
    rcases List.mem_append.mp p with u | v
    · exact x (s := s) (b := b+1) (fun i => by have := g i; omega) (by omega) _ u
    · have l : ∀ i, push (b+1) s i < b+1+size a :=
        pushAll (P := fun j => j < b+1+size a) (by omega) (fun i => by have := g i; omega)
      exact y l (by omega) _ v

  | check i j t ih =>
    simp only [size] at z
    have := positive t
    have hi := g i
    have hj := g j
    intro r h
    rw [rules] at h
    rcases List.mem_cons.mp h with rfl | p
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.zero_le _⟩
    rcases List.mem_cons.mp p with rfl | q
    · exact ⟨by dsimp; omega,by dsimp; omega,Nat.zero_le _⟩
    exact ih (s := s) (b := b+1) (fun i => Nat.lt_succ_of_lt (g i)) (by omega) _ q

theorem contained (ts : List (Expr m)) (g : m ≤ b) (z : b + count ts ≤ N) :
    TailClose.Inside 0 N (forest b ts) := by
  induction ts generalizing b with
  | nil => simp [TailClose.Inside,forest]
  | cons t ts ih =>
    rw [count] at z
    intro r h
    rw [forest] at h
    rcases List.mem_append.mp h with u | v
    · exact ranges (s := Fin.val) (b := b) t (fun i => by omega) (by omega) _ u
    · exact ih (by omega) (by omega) _ v

theorem slotRule (i : Fin m) : Fits n a (rules s b (.slot i)) ↔ Link n (a (s i)) (a b) := by
  simp [rules,Fits,Agree,Series.zero]

theorem laterRule (t : Expr m) : Fits n a (rules s b (.later t)) ↔
    Link n (a (b+1)) ((a b).drop 1) ∧ Fits n a (rules s (b+1) t) := by
  simp [rules,Fits.cons,Agree]

theorem joinRule (f t : Expr m) : Fits n a (rules s b (.join f t)) ↔
    Link n ((a (b+1)).drop 1) (a b) ∧
    Call n (a (b+1)) (a (b+1+size f)) ∧
    Fits n a (rules s (b+1) f) ∧ Fits n a (rules s (b+1+size f) t) := by
  simp [rules,Fits.cons,Fits.append,Agree]

theorem bindRule (x : Expr m) (t : Expr (m+1)) : Fits n a (rules s b (.bind x t)) ↔
    Link n (a (b+1+size x)) (a b) ∧
    Fits n a (rules s (b+1) x) ∧ Fits n a (rules (push (b+1) s) (b+1+size x) t) := by
  simp [rules,Fits.cons,Fits.append,Agree,Series.zero]

theorem checkRule (i j : Fin m) (t : Expr m) : Fits n a (rules s b (.check i j t)) ↔
    Link n (a (b+1)) (a (s i)) ∧ Link n (a (s j)) (a b) ∧ Fits n a (rules s (b+1) t) := by
  simp [rules,Fits.cons,Agree,Series.zero]

end FrontierResearch.JointSupply
