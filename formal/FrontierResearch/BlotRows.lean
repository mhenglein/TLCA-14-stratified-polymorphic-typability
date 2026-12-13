import FrontierResearch.BlotTest
import FrontierResearch.ColumnLimitExact

namespace FrontierResearch.Blot
open Term Column

theorem feedSame (m : Nat) (w : List Bool) (q : Same ident 0 f) (ne : f ≠ .var 0) :
    Same ident 0 (feed m f w) ∧ feed m f w ≠ .var 0 := by
  induction w generalizing f with
  | nil => exact ⟨q,ne⟩
  | cons a _ ih =>
    exact ih ⟨fun v => (ne v).elim,q,isolated (itemClosed _ a)⟩ (by simp)

theorem rowSame (m : Nat) (h : w[0]? = some false) :
    Same ident 0 (feed m (.var 0) w) ∧ feed m (.var 0) w ≠ .var 0 := by
  cases w with
  | nil => cases h
  | cons a w =>
    simp at h
    subst a
    exact feedSame m w ⟨fun _ => rfl,trivial,isolated (itemClosed _ _)⟩ (by simp)

def line (n : Nat) (i : Fin h) := point n i.succ

theorem firstSame (i : Fin h) (n : Nat) :
    Same ident 0 (.app (feed (n-1) (.var 0) (line n i).u)
      (feed (n-1) (.var 0) (line n i).v)) := by
  have u : (line n i).u[0]? = some false := by
    simp [line,point,storeBits,width,List.getElem?_replicate]
  have v : (line n i).v[0]? = some false := by
    have e := (diagonal n i.succ 0).mpr (by intro e; exact Nat.succ_ne_zero _ (congrArg Fin.val e))
    exact e.symm.trans u
  obtain ⟨l,w⟩ := rowSame (n-1) u
  exact ⟨fun x => (w x).elim,l,(rowSame _ v).1⟩

theorem off (pos : 2 ≤ n) (i : Fin h) (j : Fin (h+1)) :
    Typable n ((line n i).run j) ↔ i.succ ≠ j :=
  ((line n i).lookup pos j).trans (diagonal _ _ _)

/-- No restriction on the binary predicate yet. -/
theorem rootOnly (pos : 2 ≤ n) (ok : Sound n alarm later) (i : Fin h) :
    Detect n alarm later ((line n i).run i.succ) ↔
      ∃ l r, Thin 0 (line n i).fn l ∧ Thin 0 (pick n i.succ) r ∧ alarm l r := by
  have other := (off pos i 0).mpr (by intro e; exact Nat.succ_ne_zero _ (congrArg Fin.val e))
  have yes : Typable n ((storeBits n (fun _ : Fin (h+1) => false)).run i.succ) :=
    (indexed pos _ _).mpr rfl
  have f (w : List Bool) := feedFinal (f := .var 0) Final.var rfl (n-1) w
  exact collapse (by omega) ok
    ((f _).app (f _) (flat rfl _)).lam (wrapFinal (Silent.firstFinal _) _)
    (firstSame i n) Nat.zero_lt_one other.function yes.argument
    (fun b => monotone (Nat.zero_le _) ((line n i).goodStep i.succ b))

/-- An arbitrary union of rectangles. On a finite list of tags each
test is free to compute anything at all on either entire operand. -/
def Pairs {α : Type} (l r : α → Term → Prop) (f x : Term) := ∃ j, l j f ∧ r j x

theorem tag (pos : 2 ≤ n) {α : Type} {l r : α → Term → Prop}
    (ok : Sound n (Pairs l r) later) (i : Fin h)
    (d : Detect n (Pairs l r) later ((line n i).run i.succ)) :
    ∃ b, (∃ x, Thin 0 (pick n i.succ) x ∧ r b x) ∧
      ∀ j : Fin h, (∃ x, Thin 0 (pick n j.succ) x ∧ r b x) → i = j := by
  obtain ⟨f,x,p,q,b,w,e⟩ := (rootOnly pos ok i).mp d
  refine ⟨b,⟨x,q,e⟩,?_⟩
  rintro j ⟨y,a,z⟩
  by_cases same : i = j
  · exact same
  · have good := (off pos i j.succ).mpr (by simpa using same)
    exact (ok.root f y (thin (by omega) good (.app p a)) ⟨b,w,z⟩).elim

theorem lower (pos : 2 ≤ n) {α : Type} {l r : α → Term → Prop}
    (ok : Sound n (Pairs l r) later) (xs : List α) (all : ∀ b, b ∈ xs)
    (full : ∀ i : Fin h, Detect n (Pairs l r) later ((line n i).run i.succ)) :
    h ≤ xs.length := by
  have g := fun i => tag pos ok i (full i)
  let b := fun i => Classical.choose (g i)
  have spec := fun i => Classical.choose_spec (g i)
  have inj : ∀ ⦃i j⦄, b i = b j → i = j := by
    intro i j e
    exact (spec i).2 j (by rw [show Classical.choose (g i) = _ from e]; exact (spec j).1)
  have distinct : ((List.finRange h).map b).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange h).imp (fun i e => i (inj e)))
  have count := distinct.length_le_of_subset (l₂ := xs) (fun {_} _ => all _)
  simpa using count

/-- Any h columns after the reserved first position. The h tests
remain sound on arbitrary terms, even outside the family. -/
theorem upper (pos : 2 ≤ n) (h : Nat) :
    ∃ l r : Fin h → Term → Prop, Sound n (Pairs l r) (fun _ => False) ∧
      ∀ (p : Rows n (h+1)) (i : Fin h),
        Detect n (Pairs l r) (fun _ => False) (p.run i.succ) ↔ ¬ Typable n (p.run i.succ) := by
  let l := fun i : Fin h => (checkAt n (h+1)).left i.succ
  let r := fun i : Fin h => (checkAt n (h+1)).right i.succ
  have ok : Sound n (Pairs l r) (fun _ => False) := by
    refine ⟨?_,fun _ _ x => x⟩
    rintro f x t ⟨j,u,v⟩
    exact (safeAt pos (h+1)).1 f x j.succ t u v
  refine ⟨l,r,ok,fun p i => ⟨sound (by omega) ok,fun bad => ?_⟩⟩
  exact .fire ⟨i,⟨p,rfl,fun a => bad ((p.lookup pos i.succ).mpr a)⟩,rfl⟩

end FrontierResearch.Blot
