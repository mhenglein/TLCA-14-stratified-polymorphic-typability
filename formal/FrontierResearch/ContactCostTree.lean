import FrontierResearch.ContactCost

namespace FrontierResearch.Contact.Local
open Trial

/-- Count full incoming layers, even if acceptance skips the last suffix. -/
def entries (n : Nat) : List Tagged → Nat
  | [] => 0
  | x::xs => xs.length+1 + match _e : advance (next n) (x::xs) with
    | none => 0
    | some ys => entries n ys
termination_by xs => remaining xs
decreasing_by exact layerDrop _e

def tree (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + b * tree b k

theorem geometric (b k : Nat) : (b+1)^k = 1 + b * tree (b+1) k := by
  induction k with
  | zero => simp [tree]
  | succ k ih =>
    rw [Nat.pow_succ,ih,tree,Nat.mul_add b 1,Nat.mul_one,Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc,Nat.mul_comm (tree _ _) (b+1)]
    omega

variable {V : Tagged → Prop} {B n : Nat}

def Branching (n B : Nat) (V : Tagged → Prop) :=
  ∀ {x ys}, V x → next n x = some ys → ys.length ≤ B ∧ ∀ y ∈ ys, V y

theorem perLayer (p : Branching n B V) (h : ∀ x ∈ xs, V x)
    (a : advance (next n) xs = some ys) :
    ys.length ≤ xs.length * B ∧ ∀ y ∈ ys, V y := by
  induction xs generalizing ys with
  | nil => cases a; simp
  | cons x xs ih =>
    obtain ⟨l,f,r,g,rfl⟩ := parts a
    obtain ⟨u,v⟩ := p (h _ List.mem_cons_self) f
    obtain ⟨s,t⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m)) g
    rw [List.length_append,List.length_cons,Nat.succ_mul,List.forall_mem_append]
    exact ⟨by omega,v,t⟩

theorem treeBound (p : Branching n B V) (h : ∀ x ∈ xs, V x)
    (kmax : remaining xs ≤ k) : entries n xs ≤ xs.length * tree B k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [entries]
    | cons => rw [remaining] at kmax; omega
  | succ k ih =>
    cases xs with
    | nil => simp [entries]
    | cons x xs =>
      rw [entries,tree,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
      apply Nat.add_le_add_left
      cases e : advance (next n) (x::xs) with
      | none => exact Nat.zero_le _
      | some ys =>
        obtain ⟨l,v⟩ := perLayer p h e
        exact Nat.le_trans (ih v (by have := layerDrop e; omega)) (Nat.mul_le_mul_right _ l)

end FrontierResearch.Contact.Local
