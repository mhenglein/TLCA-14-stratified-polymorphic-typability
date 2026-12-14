import FrontierResearch.SpineBoundBase

namespace FrontierResearch.SpineBound
open Ty

/-- Beyond the p adjustable domains, retain the successive
domains of the simple type at height r. -/
def Fixed (k r p : Nat) (as : List Ty) :=
  ∀ j a, as[j]? = some a → p ≤ j → a = base k (r-j-(k+1))

theorem rest (h : Fixed k r p (a::as)) : Fixed k (r-1) (p-1) as := by
  intro j b v le
  rw [h (j+1) b (by exact v) (by omega),show r-(j+1)=r-1-j by omega]

theorem fixedRow (l : as.length ≤ r) (q : Fixed k r 0 as) :
    base k r = row as (base k (r-as.length)) := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons] at l
    rw [firstArrow (by omega : 0 < r),ih (by omega) (rest q),row,List.length_cons,
      show r-(as.length+1)=r-1-as.length by omega]
    exact congrArg (fun b => Ty.arr b _) (q 0 a rfl (Nat.zero_le _)).symm

/-- Stop early by restoring unused domains. Continue past p by
reading the already determined domains. -/
theorem choose (l : as.length ≤ r) (g : p ≤ r) (q : Fixed k r p as)
    (c : Clean (.scope 0) as) :
    ∃ us : List Ty, us.length = p ∧ Clean (.scope 0) us ∧
      row us (base k (r-p)) = row as (base k (r-as.length)) := by
  induction p generalizing as r with
  | zero => exact ⟨[],rfl,by simp [Clean],fixedRow l q⟩
  | succ p ih =>
    cases as with
    | nil =>
      obtain ⟨us,len,cl,w⟩ := ih (as := []) (r := r-1) (by simp) (by omega)
        (by simp [Fixed]) (by simp [Clean])
      refine ⟨base k (r-(k+1)) :: us,by simp [len],
        List.forall_mem_cons.mpr ⟨closed _ _,cl⟩,?_⟩
      rw [row,row,show r-(p+1)=r-1-p by omega,w]
      exact (firstArrow (k := k) (by omega : 0 < r)).symm
    | cons a as =>
      obtain ⟨u,v⟩ := List.forall_mem_cons.mp c
      rw [List.length_cons] at l
      obtain ⟨us,len,cl,w⟩ := ih (r := r-1) (by omega) (by omega) (rest q) v
      refine ⟨a::us,by simp [len],List.forall_mem_cons.mpr ⟨u,cl⟩,?_⟩
      rw [row,show r-(p+1)=r-1-p by omega,w,row,List.length_cons,
        show r-(as.length+1)=r-1-as.length by omega]

theorem useTail (pos : 2 ≤ n) (g : n ≤ r) (d : Deriv n Γ f (supplier n k r))
    (l : as.length ≤ r-1) (v : Fixed k (r-1) (n-2) as) (c : Clean (.scope 0) as) :
    Deriv n Γ f (.arr (base k (r-(k+1))) (row as (base k (r-1-as.length)))) := by
  obtain ⟨us,len,cl,w⟩ := choose l (by omega) v c
  rw [← w]
  have z : Clean (.scope 0) [base k (r-(k+1))] := by
    intro a h; rw [List.mem_singleton.mp h]; exact closed _ _
  exact openFields z (closed _ _) (by simp; omega) cl (by rw [len]; exact d)

end FrontierResearch.SpineBound
