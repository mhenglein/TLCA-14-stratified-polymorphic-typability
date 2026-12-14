import FrontierResearch.SpanExact

namespace FrontierResearch.SpineBound
open Ty

/-- A list of input types, followed by a fixed return. -/
def row : List Ty → Ty → Ty
  | [], b => b
  | a::as, b => .arr a (row as b)

/-- Fill the next p places with independent parameters.
The first occurrence refers to the outermost binder. -/
def fields : Nat → Ty → Ty
  | 0, b => b
  | p+1, b => .arr (.ref p) (fields p b)

def bindAll : Nat → Ty → Ty
  | 0, b => b
  | p+1, b => .all (bindAll p b)

def pack (as : List Ty) (p : Nat) (b : Ty) :=
  bindAll p (row as (fields p b))

theorem concat (as ds : List Ty) (b : Ty) :
    row (as ++ ds) b = row as (row ds b) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,row,ih]

theorem fieldsScope (c : Closed b) (p : Nat) : (fields p b).ok (.scope p) := by
  induction p with
  | zero => exact c
  | succ p ih => exact ⟨Nat.lt_succ_self _,Ty.weaken ih (Nat.le_succ _)⟩

theorem access (as : List Ty) (p d : Nat) (t : Ty) :
    openAt u d (bindAll p (row as t)) =
      bindAll p (openAt u (d+p) (row as t)) ∧
    (bindAll p (row as t)).level d = (row as t).level (d+p) := by
  induction p generalizing d with
  | zero => exact ⟨rfl,rfl⟩
  | succ p ih =>
    obtain ⟨e,z⟩ := ih (d+1)
    rw [bindAll,openAt,level,e,z,show d+1+p=d+(p+1) by omega]
    exact ⟨rfl,rfl⟩

theorem oneField (ca : Clean (.scope 0) as) (cb : Closed b) (p : Nat) :
    openAt u p (row as (fields (p+1) b)) = row (as ++ [u]) (fields p b) ∧
    (row as (fields (p+1) b)).level p = as.length + 2 := by
  induction as with
  | nil =>
    obtain ⟨e,z⟩ := Ty.unchanged (u := u) (fieldsScope cb p)
    simp [row,fields,openAt,level,e,z,forkCost]
  | cons a as ih =>
    obtain ⟨c,r⟩ := List.forall_mem_cons.mp ca
    obtain ⟨e,z⟩ := Ty.unchanged (u := u) (Ty.weaken c (Nat.zero_le p))
    obtain ⟨g,h⟩ := ih r
    simp only [row,List.cons_append,openAt,level,e,z,g,h,List.length_cons,forkCost]
    simp

/-- The level of the next parameter only counts earlier inputs.
The later parameters and the size of u have no effect. -/
theorem next (ca : Clean (.scope 0) as) (cb : Closed b) (p : Nat) :
    let t := bindAll p (row as (fields (p+1) b))
    openAt u 0 t = pack (as ++ [u]) p b ∧ t.level 0 = as.length + 2 := by
  obtain ⟨e,z⟩ := access (u := u) as p 0 (fields (p+1) b)
  obtain ⟨g,h⟩ := oneField (u := u) ca cb p
  simp only [Nat.zero_add,g,h] at e z
  exact ⟨e,z⟩

end FrontierResearch.SpineBound
