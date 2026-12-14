import FrontierResearch.SpanLine

namespace FrontierResearch.Span.Tree
open Term Ty

theorem move (t : Tree m) (o p : Nat) (ρ : Nat → Nat)
    (e : ∀ i, ρ (i + o) = i + p) : (t.term o).ren ρ = t.term p := by
  induction t generalizing o p ρ with
  | slot i => rw [term,term,ren,e]
  | later t ih =>
    rw [term,term,ren,ih (o+1) (p+1)]
    intro i
    rw [← Nat.add_assoc,← Nat.add_assoc,liftIndex,e]
  | join _ _ l r => rw [term,term,ren,l o p ρ e,r o p ρ e]

theorem delayTerm (o : Nat) (t : Tree m) :
    term o (.later t) = (t.term o).discard := by
  change Term.lam _ = Term.lam ((t.term o).ren Nat.succ)
  rw [move t o (o+1) _ (fun _ => rfl)]

/-- Check also the skipped positions whose length is used by
some projection. Unmarked positions need no extra equality. -/
def Enough (k : Nat) (h : Fin m → Nat) : Tree m → Prop
  | .slot _ => True
  | .later t => Enough k h t
  | .join f a => Enough k h f ∧ Enough k h a ∧
      (marked h (f.lengthAt k h) → f.lengthAt k h = a.lengthAt k h + (k+1))

theorem step {h : Fin m → Nat} {f a : Tree m} (p : Enough k h (.join f a)) :
    (join f a).lengthAt k h + 1 = f.lengthAt k h := by
  cases e : (f.result k).2 with
  | zero =>
    have eq := p.2.2 (show marked h (f.lengthAt k h) from
      ⟨(f.result k).1,by simp [lengthAt,e]⟩)
    simp only [lengthAt,result,e] at *
    omega
  | succ j => simp [lengthAt,result,e,Nat.add_assoc]

theorem build {h : Fin m → Nat} {t : Tree m} (pos : 2 ≤ n)
    (p : Enough k h t) (c : Clean (.scope 0) Γ)
    (v : ∀ i, Γ[i.val+o]? = some (line k h (h i))) :
    Deriv n Γ (t.term o) (line k h (t.lengthAt k h)) := by
  induction t with
  | slot i => exact .var (v i)
  | later t ih =>
    rw [delayTerm]
    exact Span.later c (ih p)
  | join f a x y =>
    have w := x p.1
    rw [← step p] at w
    apply applyAt pos w (y p.2.1)
    rw [step p]
    exact p.2.2

/-- When the binder can be opened above the cutoff the same
projection can start each call independently. -/
theorem flexible (t : Tree m) (hi : k+2 ≤ n) (c : Clean (.scope 0) Γ)
    (v : ∀ i : Fin m, Γ[i.val+o]? = some (selector k)) :
    Deriv n Γ (t.term o) (waitFor (t.result k).2 (selector k)) := by
  induction t with
  | slot i => exact .var (v i)
  | later t ih =>
    rw [delayTerm]
    exact ih.discard c
  | join f a x y =>
    have ca := waitClosed (a.result k).2 (selectorClosed k)
    rw [result]
    cases e : (f.result k).2 with
    | zero =>
      rw [e] at x
      have d := Deriv.app (startCall x hi ca) y
      rw [addWait] at d
      exact d
    | succ j =>
      rw [e] at x
      exact .app (skipCall x (by omega) (selectorClosed k) ca) y

end FrontierResearch.Span.Tree
