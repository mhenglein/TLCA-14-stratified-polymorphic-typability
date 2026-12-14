import FrontierResearch.TailBuildPrefix

namespace FrontierResearch.TailDemand
open Ty SpineBound

def Series.mark (a : Series) (i : Nat) : Series := ⟨a.height,fun j => i = j ∨ a.hit j⟩

theorem Series.past (a : Series) (l : i < j) : (a.mark i).drop j = a.drop j := by
  refine Series.eqOf rfl ?_
  intro r
  exact or_iff_right (by omega : ¬ i = j+r)

theorem Series.advance (a : Series) (i : Nat) :
    (a.mark (i+1)).drop 1 = (a.drop 1).mark i := by
  refine Series.eqOf rfl ?_
  intro r
  simp [Series.drop,Series.mark,Nat.add_comm 1]

/-- A single change has one occurrence in the body of the
prefix. All marked domains use suffixes past that occurrence. -/
theorem markRaw (l : p < k+1) (a : Series) (g : i ≤ p) :
    raw k p (a.mark i) =
      openAt (form k p (a.drop (i+(k+1)))) (p-i) (raw k p a) := by
  induction i generalizing a with
  | zero =>
    rw [raw,raw.eq_def k p a,show (a.mark 0).height = a.height from rfl]
    split
    · rfl
    rw [if_pos (show (a.mark 0).hit 0 from .inl rfl),
      a.past (show 0 < k+1 by omega),a.past (show 0 < 1 by decide),
      Nat.zero_add,Nat.sub_zero,openAt,openAt,(Ty.unchanged (scope k p _)).1]
    split
    · exact congrArg (fun t => Ty.arr t (.all (raw k p (a.drop 1))))
        (Ty.unchanged (Ty.weaken (valid k p _) (Nat.zero_le p))).1.symm
    · simp only [openAt,if_true,form]
  | succ i ih =>
    rw [raw,raw.eq_def k p a,show (a.mark (i+1)).height = a.height from rfl]
    split
    · rfl
    have e : (a.mark (i+1)).hit 0 ↔ a.hit 0 := or_iff_right (Nat.succ_ne_zero _)
    rw [propext e,a.past (show i+1 < k+1 by omega),a.advance,openAt,openAt,ih _ (by omega),
      Series.twice,show 1+(i+(k+1))=i+1+(k+1) by omega,show p-i=p-(i+1)+1 by omega]
    split
    · exact congrArg (fun t => Ty.arr t _)
        (Ty.unchanged (Ty.weaken (valid k p _) (Nat.zero_le (p-(i+1))))).1.symm
    · rw [openAt,if_neg (by omega : p-(i+1) ≠ p)]

theorem flexible (k p) (a : Series) : Budget (p+2) (p+1) (raw k p a) :=
  fun i _ => Nat.le_trans (cost k p a i) (Nat.sub_le _ _)

theorem addMark (l : p < k+1) (g : i ≤ p)
    (v : Deriv (p+2) Γ t (form k p a)) :
    Deriv (p+2) Γ t (form k p (a.mark i)) := by
  rw [form,markRaw l a g]
  exact fixAt v (flexible _ _ _) (valid _ _ _) (by omega)

end FrontierResearch.TailDemand
