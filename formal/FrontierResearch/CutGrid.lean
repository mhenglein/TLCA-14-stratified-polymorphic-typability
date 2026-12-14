import FrontierResearch.CutLimit

namespace FrontierResearch.Cut

/-- A position gives the request. The request and reply together
identify the position and the digit. -/
structure Grid (w h d : Nat) where
  row : Fin d → Fin w
  code : Fin d → Fin h → Fin w
  unique : ∀ i j x y, row i = row j → code i x = code j y → i = j ∧ x = y

namespace Grid

/-- Use 2t requests. A reply gives one of t columns and a bit. -/
def binary (t : Nat) : Grid (2*t) 2 ((2*t)*t) where
  row i := ⟨i.val / t,by
    have z : 0 < t := by
      cases t with
      | zero => exact Fin.elim0 i
      | succ => omega
    exact (Nat.div_lt_iff_lt_mul z).mpr i.isLt⟩
  code i x := ⟨2*(i.val % t) + x.val,by
    have z : 0 < t := by
      cases t with
      | zero => exact Fin.elim0 i
      | succ => omega
    have := Nat.mod_lt i.val z
    omega⟩
  unique i j x y a b := by
    have e : i.val / t = j.val / t := congrArg Fin.val a
    have z : 2*(i.val % t) + x.val = 2*(j.val % t) + y.val := congrArg Fin.val b
    have f : i.val % t = j.val % t := by omega
    refine ⟨Fin.ext ?_,Fin.ext (by omega)⟩
    calc
      i.val = i.val % t + t * (i.val / t) := (Nat.mod_add_div ..).symm
      _ = j.val := by rw [e,f,Nat.mod_add_div]

variable (G : Grid w h d)

def valid (a : Choice h d) (i j : Fin w) :=
  ∃ z, G.row z = i ∧ G.code z (a z) = j

def region (a : Choice h d) : Region (Fin w) (Fin w) where
  enter i := i
  move _ _ := False
  leave := G.valid a
  accept _ := False

theorem matchAt (a b : Choice h d) (z : Fin d)
    (v : G.valid a (G.row z) (G.code z (b z))) : a z = b z := by
  obtain ⟨i,r,e⟩ := v
  obtain ⟨q,u⟩ := G.unique i z (a i) (b z) r e
  subst i
  exact u

/-- A call can choose any row. Every reply must be valid in the
outside word, or the continuation repeats forever. -/
def inspector (b : Choice h d) : Outside (Fin w) (Option Prop) where
  start := none
  move x y := ∃ p, x = some p ∧ y = some p ∧ ¬ p
  call x i k := x = none ∧ k = fun j => some (G.valid b i j)
  accept _ := False

theorem noLoop {R : X → X → Prop} (h : Acc R x) : ¬ R x x := by
  induction h with
  | intro x _ ih => exact fun e => ih x e e

theorem safe (a b : Choice h d) : Terminates (G.region a) (G.inspector b) ↔ a = b := by
  constructor
  · intro stop
    funext z
    have q := stop.inv (Back.visit (i := G.row z) (k := fun j => some (G.valid b (G.row z) j))
      ⟨rfl,rfl⟩)
    have u := q.inv (Back.reply (j := G.code z (a z)) ⟨z,rfl,rfl⟩)
    apply Eq.symm
    apply G.matchAt b a z
    apply Classical.byContradiction
    intro bad
    exact noLoop u (.stay ⟨_,rfl,rfl,bad⟩)
  · rintro rfl
    refine Acc.intro _ ?_
    intro y p
    cases p with
    | stay f => obtain ⟨_,e,_⟩ := f; cases e
    | @visit _ i k f =>
      obtain ⟨_,rfl⟩ := f
      refine Acc.intro _ ?_
      intro y r
      cases r with
      | inside v => contradiction
      | reply v =>
        refine Acc.intro _ ?_
        intro y s
        cases s with
        | stay z => obtain ⟨_,e,_,bad⟩ := z; cases e; exact (bad v).elim
        | visit z => cases z.1

end Grid
end FrontierResearch.Cut
