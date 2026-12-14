import FrontierResearch.InheritFace

namespace FrontierResearch.Inherit
open Ty Term Uniform Redirect

theorem openAlong (o : Opens n a b k) (l : 0 < left a) : Opens n a.face b.face k := by
  induction o with
  | nil => exact .nil
  | @step u b _ _ cost c t _ ih =>
    have s : 0 < left b := l
    have r := ih (Nat.lt_of_lt_of_le s (leftOpen b))
    rw [openFace s] at r
    exact .step (Nat.le_trans (levelLE b _) cost) c t r

/-- Reach an arrow by replacing leading binders by an atom.
No term search needs to choose this atom. -/
theorem expose (m : Trim n a) (l : 0 < left a) :
    ∃ c r k, Opens n a (.arr c r) k ∧ Trim n c ∧ left a ≤ left c + 1 := by
  suffices ∀ j a, a.leading ≤ j → Trim n a → 0 < left a →
      ∃ c r k, Opens n a (.arr c r) k ∧ Trim n c ∧ left a ≤ left c + 1 from
    this _ a (Nat.le_refl _) m l
  intro j
  induction j with
  | zero =>
    intro a bound t pos
    cases a with
    | atom | ref => exact (Nat.lt_irrefl _ pos).elim
    | arr => exact ⟨_,_,_,.nil,t.1,Nat.le_refl _⟩
    | all => simp [leading] at bound
  | succ j ih =>
    intro a bound t pos
    cases a with
    | atom | ref => exact (Nat.lt_irrefl _ pos).elim
    | arr => exact ⟨_,_,_,.nil,t.1,Nat.le_refl _⟩
    | all b =>
      have ne : b ≠ .ref 0 := by
        rintro rfl
        exact Nat.lt_irrefl _ pos
      have g := leftOpen b (d := 0) (u := .atom 0)
      have r : (openAt (.atom 0) 0 b).leading ≤ j :=
        by rw [leadingOpen t.2 ne]; exact Nat.le_of_succ_le_succ bound
      have h : Closed (.atom 0) := trivial
      obtain ⟨_,_,_,p,q,w⟩ := ih _ r (t.2.openAt h trivial) (Nat.lt_of_lt_of_le pos g)
      exact ⟨_,_,_,.step t.1.2 h trivial p,q,Nat.le_trans g w⟩

/-- The two types are adjacent projections. Open their leading
quantifiers together. At the first arrow the premises match. -/
theorem matchFaces (m : Trim n c) (l : 2 ≤ left c)
    (f : Deriv n Γ t c.face) (u : Deriv n Γ v c.face.face) :
    ∃ r, Deriv n Γ (.app t v) r := by
  have s : 0 < left c := by omega
  obtain ⟨a,_,_,o,ma,len⟩ := expose m s
  have := length s
  have p := openAlong o s
  have q := openAlong p (by omega)
  have pos : 0 < left a := by omega
  obtain ⟨_,_,_,r,_⟩ := expose ma pos
  have d : Deriv n Γ t a := replay p f
  have e : Deriv n Γ v a.face := replay q u
  exact ⟨_,.app (replay r d) (replay (openAlong r pos) e)⟩

/-- Transport a self-call two places down the left path. -/
theorem self (s : SelfCall i t) (d : Reduced n Γ t r q) (g : TrimEnv n Γ)
    (e : Γ[i]? = some a) (l : 2 ≤ left a) :
    ∃ b, Deriv n [a.face.face] (.app (.var 0) (.var 0)) b := by
  induction d generalizing i with
  | var => cases s
  | lam _ m _ ih =>
    cases s with
    | under z => exact ih z (List.forall_mem_cons.mpr ⟨m,g⟩) e
  | app f v p q =>
    cases s with
    | left z => exact p z g e
    | right z => exact q z g e
    | here =>
      exact matchFaces (v.trim g) (Nat.le_trans l (grows v.forget e))
        (twice f.forget e l) (twice v.forget e l)
  | gen _ _ _ ih | inst _ _ _ _ ih => exact ih s g e

end FrontierResearch.Inherit
