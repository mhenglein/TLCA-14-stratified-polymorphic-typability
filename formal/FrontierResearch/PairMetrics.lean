import FrontierResearch.PairLists

namespace FrontierResearch.Pair
open Difference hiding size
open Term Word Switch Binding Hide

/-- Put r unused parameters around each table, and supply the extra
arguments in the active call too. -/
def block (r : Nat) (a : Fin d → Fin h) := table (h+d+r) (edges a)

def program (r k : Nat) (a b : Fin d → Fin h) :=
  test (h+d+r) k (block r a) (block r b)

theorem wider (a : Fin d → Fin h) (r : Nat) : Fits (h+d+r) (edges a) := by
  intro e p
  obtain ⟨x,y⟩ := fits a e p
  exact ⟨by omega,by omega⟩

theorem blockForm (r : Nat) (a : Fin d → Fin h) :
    Scoped 0 (block r a) ∧ Final (block r a) :=
  ManyCalls.tableForm (wider a r)

theorem padding (r : Nat) (a : Fin d → Fin h) : block r a = wrap r (part a) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [wrap,← ih]; rfl

theorem padded (pos : 1 ≤ n) (r k : Nat) (a b : Fin d → Fin h) :
    Typable n (program r k a b) ↔ k+2 ≤ n ∨ a = b :=
  (exact pos (wider a r) (wider b r)).trans (or_congr Iff.rfl (agree a b))

theorem singleRoot (r k : Nat) (a b : Fin d → Fin h) :
    Scoped 0 (program r k a b) ∧ ∃ t, OnlyRoot (program r k a b) t :=
  ⟨(shape (h+d+r) k (blockForm r a) (blockForm r b)).1,
    _,(shape (h+d+r) k (blockForm r a) (blockForm r b)).2⟩

theorem blockSize (r : Nat) (a : Fin d → Fin h) :
    size (block r a) = h+d+r + 2 + 4*(h-1+d) := by
  have e (g : Graph) : size (emit g) = 1 + 4*g.length := by
    induction g with
    | nil => rfl
    | cons v g ih =>
      rcases v with ⟨i,j⟩
      rw [emit,size,ih,size,size,size,List.length_cons]; omega
  have w (r : Nat) (t : Term) : size (wrap r t) = size t + r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [wrap,size,ih,Nat.add_assoc]
  rw [block,table,w,size,e]
  simp only [edges,chain,List.length_append,List.length_map,List.length_range,List.length_finRange]
  omega

theorem programSize (r k : Nat) (a b : Fin d → Fin h) :
    size (program r k a b) =
      2*(h+d+r + 2 + 4*(h-1+d)) + (h+d+r)*(k+3) + 4*k + 12 := by
  have firstSize : size (first k) = k+2 := by
    have q (k i) : size (delay i k) = k+1 := by
      induction k generalizing i <;> simp_all [delay,size]
    rw [first,size,q]
  have given (m : Nat) (f : Term) :
      size (give m f (fun _ => first k)) = size f + m*(k+3) := by
    induction m generalizing f with
    | zero => simp [give]
    | succ m ih => rw [give,ih,size,firstSize,Nat.succ_mul]; omega
  have trailSize (i : Nat) (f : Term) : size (trail i f) = size f + 3*i := by
    induction i generalizing f with
    | zero => simp [trail]
    | succ i ih => rw [trail,ih,size,ident,size,size]; omega
  simp only [program,test,body,read,size,given,trailSize,firstSize,blockSize]
  omega

end FrontierResearch.Pair
