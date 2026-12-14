import FrontierResearch.SpineBoundOpen

namespace FrontierResearch.SpineBound
open Term Ty

/-- A simple type at each height. All the quantifiers will be
outside the type of a supplied projection. -/
def base (k : Nat) : Nat → Ty
  | 0 => .atom 0
  | j+1 => .arr (base k (j-k)) (base k j)
termination_by j => j

theorem closed (k r : Nat) : Closed (base k r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => rw [base]; trivial
    | succ j => rw [base]; exact ⟨ih _ (by omega),ih j (by omega)⟩

theorem firstArrow (h : 0 < r) :
    base k r = .arr (base k (r-(k+1))) (base k (r-1)) := by
  cases r with
  | zero => contradiction
  | succ j => rw [base,Nat.succ_sub_succ,Nat.add_sub_cancel]

theorem holdBase (v : Γ[i]? = some (base k r)) (d : Nat) :
    Deriv n Γ (delay i d) (base k (r+d)) := by
  induction d generalizing Γ i with
  | zero => exact .var v
  | succ d ih =>
    rw [← Nat.add_assoc,base,delay]
    exact .lam (closed _ _) (ih (i := i+1) v)

theorem holdRow (v : Γ[i]? = some (base k r)) (c : Clean (.scope 0) us) (d : Nat) :
    Deriv n Γ (delay i (us.length+d)) (row us (base k (r+d))) := by
  induction us generalizing Γ i with
  | nil => simpa [row] using holdBase (n := n) v d
  | cons u us ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp c
    rw [List.length_cons,Nat.succ_add,delay]
    exact .lam a (ih (i := i+1) v b)

def supplier (n k h : Nat) :=
  pack [base k (h-(k+1))] (n-2) (base k (h-1-(n-2)))

theorem supply (le : n ≤ k+1) (g : k+1 ≤ h) :
    Deriv n [] (first k) (supplier n k h) := by
  apply abstractFields (by simp [Clean,show Closed (base k (h-(k+1))) from closed _ _]) (closed _ _)
  intro us e c
  have v := holdRow (n := n) (i := 0) (Γ := [base k (h-(k+1))])
    (r := h-(k+1)) (k := k) rfl c (k-(n-2))
  rw [show us.length+(k-(n-2))=k by omega,
    show h-(k+1)+(k-(n-2))=h-1-(n-2) by omega] at v
  exact .lam (closed _ _) v

end FrontierResearch.SpineBound
