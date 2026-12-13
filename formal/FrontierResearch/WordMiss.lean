import FrontierResearch.WordRead

namespace FrontierResearch.Word
open Term Ty Hide

theorem answerClosed : Closed answer := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩

theorem dupAt : Deriv 1 Γ dup answer :=
  .lam (a := bottom) Nat.zero_lt_one
    (.app (fromLeaf (show Deriv 1 (bottom :: Γ) (.var 0) bottom from .var rfl)
      (Nat.le_refl 1) answerClosed) (.var rfl))

def tag (j l : Nat) := if l = j then answer else Ty.arr answer answer

theorem entryAt (j l : Nat) : Deriv 1 Γ (entry j l) (tag j l) := by
  unfold entry tag
  split
  · exact dupAt
  · exact .lam answerClosed (.var rfl)

theorem tagClosed (j l : Nat) : Closed (tag j l) :=
  (entryAt (Γ := []) j l).closed (by simp [Clean])

/-- The first argument receives all the domain types, including those
of repeated variables. Only its selected return must be a function. -/
def table (h d j : Nat) (a : Nat → Nat) (l : Nat) :=
  if l = h then arrow d (tag j ∘ a) (.arr answer answer) else tag j l

theorem tableClosed (h d j : Nat) (a : Nat → Nat) (l : Nat) :
    Closed (table h d j a l) := by
  unfold table
  split
  · exact closedArrow (fun _ _ => tagClosed _ _) ⟨answerClosed,answerClosed⟩
  · exact tagClosed _ _

theorem wordAt (v : Valid h d a) (j : Nat) :
    Deriv 1 [] (word h d a) (arrow (h+1) (table h d j a) (.arr answer answer)) := by
  apply abstractAll (fun _ _ => tableClosed _ _ _ _ _)
  apply supply (a := tag j ∘ a)
  · apply Deriv.var
    rw [lookup (Nat.lt_succ_self h)]
    simp [table]
  · intro q e
    have l := v q e
    apply Deriv.var
    rw [lookup (by omega)]
    simp [table,Nat.ne_of_lt l]

theorem offerAt (lt : i < d) (ne : a i ≠ j) (h l : Nat) :
    Deriv 1 Γ (offer h d i j l) (table h d j a l) := by
  unfold offer table
  split
  · apply abstractAll (fun _ _ => tagClosed _ _)
    apply Deriv.var
    rw [lookup lt]
    simp [tag,ne]
  · exact entryAt _ _

theorem miss (v : Valid h d a) (lt : i < d) (ne : a i ≠ j) :
    Typable 1 (.app (readAt h d i j) (word h d a)) := by
  have w := wordAt v j
  refine ⟨[],answer,by simp [Clean],.app (.lam (w.closed (by simp [Clean])) (.app ?_ dupAt)) w⟩
  exact supply (a := table h d j a) (.var rfl) fun l _ => offerAt lt ne h l

theorem readExact (pos : 1 ≤ n) (v : Valid h d a) (lt : i < d) :
    Typable n (.app (readAt h d i j) (word h d a)) ↔ a i ≠ j := by
  constructor
  · intro ok e
    subst j
    exact hit v lt n ok
  · exact fun ne => monotone pos (miss v lt ne)

end FrontierResearch.Word
