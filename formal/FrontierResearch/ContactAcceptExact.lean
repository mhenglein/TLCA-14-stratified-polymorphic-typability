import FrontierResearch.ContactAccept
import FrontierResearch.Active

namespace FrontierResearch.Contact.Early
open FrontierResearch Term

theorem normalApp (f a : Term) : normal (.app f a) = (neutral f && normal a) := by
  cases f <;> rfl

theorem normalSound : ∀ {t}, normal t = true → Final t := by
  intro t
  induction t with
  | var => intro _; exact .var
  | lam b ih => intro h; exact (ih h).lam
  | app f a ihf iha =>
    intro h
    cases f with
    | lam b => simp [normal] at h
    | var i =>
      have p := Bool.and_eq_true_iff.mp h
      exact Final.app (ihf p.1) (iha p.2) (by rfl)
    | app f1 f2 =>
      have p := Bool.and_eq_true_iff.mp h
      have q := p.1
      rw [neutral] at q
      have hf : normal (.app f1 f2) = true := by
        rw [normalApp]
        exact q
      exact Final.app (ihf hf) (iha p.2) (by rfl)

/-! Every Boolean normal form has a `Normal` derivation at any context size
large enough for its free indices. -/
theorem normalShapeAt : ∀ t, normal t = true → ∀ k, slots t ≤ k → Normal k t := by
  intro t h
  induction t with
  | var i =>
    intro k le
    exact .head (.var (by simp [slots] at le; omega))
  | lam b ih =>
    intro k le
    apply Normal.lam
    apply ih h (k+1) (by simp [slots] at le ⊢; omega)
  | app f a ihf iha =>
    intro k le
    cases f with
    | lam b => simp [normal] at h
    | var i =>
      have p := Bool.and_eq_true_iff.mp h
      have uf : Normal k (.var i) := ihf p.1 k (by simp [slots] at le ⊢; omega)
      have nf : Neutral k (.var i) := by cases uf with | head h => exact h
      have va : Normal k a := iha p.2 k (by simp [slots] at le ⊢; omega)
      exact .head (.app nf va)
    | app f1 f2 =>
      have p := Bool.and_eq_true_iff.mp h
      have p' := p.1
      rw [neutral] at p'
      have q : neutral f1 = true ∧ normal f2 = true := Bool.and_eq_true_iff.mp p'
      have hf : normal (.app f1 f2) = true := by
        rw [normalApp]
        exact Bool.and_eq_true_iff.mpr q
      have uf : Normal k (.app f1 f2) :=
        ihf hf k (by simp [slots] at le ⊢; omega)
      have nf : Neutral k (.app f1 f2) := by cases uf with | head h => exact h
      have va : Normal k a := iha p.2 k (by simp [slots] at le ⊢; omega)
      exact .head (.app nf va)

theorem normalShape : ∀ t, normal t = true → ∃ k, Normal k t := by
  intro t h
  exact ⟨slots t, normalShapeAt t h _ (Nat.le_refl _)⟩

theorem arityAgree : ∀ t, arity t = FrontierResearch.arity t := by
  intro t
  induction t <;> simp [arity, FrontierResearch.arity, *]

theorem costAgree (a z : Term) : twoCost a z = FrontierResearch.twoCost a z := by
  simp [twoCost, FrontierResearch.twoCost, arityAgree]

theorem acceptSound (pos : 1 ≤ n) (ok : accept n t = true) : Typable n t := by
  unfold accept at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with hn | ha
  · obtain ⟨k,h⟩ := normalShape t hn
    exact monotone (by omega) (normalOne h)
  · cases t with
    | var i => simp at ha
    | lam b => simp at ha
    | app f a =>
      cases a with
      | var i | app f' i' => simp at ha
      | lam b =>
        change (if f = duplicate then
          let z := b.subst (single (.lam b))
          normal z && decide (twoCost (.lam b) z ≤ n)
        else false) = true at ha
        by_cases eq : f = duplicate
        · rw [if_pos eq] at ha
          obtain ⟨hz,hc⟩ := Bool.and_eq_true_iff.mp ha
          subst f
          let z : Term := b.subst (single (.lam b))
          have stop : Final z := normalSound hz
          have step : Beta (.app (.lam b) (.lam b)) [] z := by
            dsimp [z]
            exact .root
          change Typable n (.app FrontierResearch.dup (.lam b))
          apply (twoStepOrder step stop n).mpr
          simpa [costAgree] using (of_decide_eq_true hc : twoCost (.lam b) z ≤ n)
        · rw [if_neg eq] at ha
          contradiction

/-! Tiny executable controls: an open normal form is accepted, the first
order boundary for `dup ident` is two, erased divergence is rejected, and an
open duplicate branch with a normal endpoint is accepted. -/
theorem controls :
    accept 1 (Term.var 99) = true ∧
    accept 1 (.app dup ident) = false ∧
    accept 2 (.app dup ident) = true ∧
    accept 2 (Term.app (Term.var 0).discard (.app dup dup)) = false ∧
    accept 2 (.app dup (.lam (.app (.var 2) (.var 0)))) = true := by
  decide

end FrontierResearch.Contact.Early
