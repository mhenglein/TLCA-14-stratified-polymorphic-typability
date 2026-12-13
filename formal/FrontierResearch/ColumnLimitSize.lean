import FrontierResearch.ColumnLimitExact
import FrontierResearch.BindingProbes

namespace FrontierResearch.Column
open Term Binding Uniform

theorem projectionSize (m : Nat) : size (first m) = m+2 := by
  have z : ∀ i, size (delay i m) = m+1 := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => intro i; rw [delay,size,ih]
  rw [first,size,z]

theorem itemSize (m : Nat) (i : Bool) : size (item m i) ≤ m+3 := by
  cases i
  · change 2 ≤ m+3
    omega
  · change size (Term.lam (first m)) ≤ m+3
    rw [size,projectionSize]
    exact Nat.le_refl _

theorem rowSize (m : Nat) (f : Term) (u : List Bool) :
    size (feed m f u) ≤ size f + u.length * (m+4) := by
  induction u generalizing f with
  | nil => simp [feed]
  | cons i u ih =>
    have z := ih (f.app (item m i))
    rw [size] at z
    rw [feed,List.length_cons,Nat.succ_mul]
    have := itemSize m i
    omega

theorem selectorSize (n : Nat) (i : Fin h) : size (pick n i) = width n h + 1 := by
  have g : ∀ (k : Nat) (t : Term), size (wrap k t) = size t + k := by
    intro k t
    induction k with
    | zero => rfl
    | succ k ih => rw [wrap,size,ih,Nat.add_assoc]
  rw [pick,g,projectionSize,width]
  omega

/-- No entry grows with the number h of possible queries. -/
theorem linearSize (pos : 2 ≤ n) (r : Rows n h) (i : Fin h) :
    size (r.run i) ≤ 6 + width n h * (2*n+7) := by
  have a := rowSize (n-1) (.var 0) r.u
  have b := rowSize (n-1) (.var 0) r.v
  rw [size,r.left] at a
  rw [size,r.right] at b
  rw [Rows.run,size,selectorSize,Rows.fn,twice,size,size]
  rw [show 2*n+7 = (n-1+4)+(n-1+4)+1 by omega,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

end FrontierResearch.Column
