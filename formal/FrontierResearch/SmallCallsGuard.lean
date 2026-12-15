import FrontierResearch.SmallCallsExact

namespace FrontierResearch.SmallCalls
open Term Shell Only

/-- The left child receives one more immediate argument.
An argument position or intervening lambda resets the count. -/
def guarded (k i d : Nat) : Term → Bool
  | .var h => decide (h ≠ i ∨ (1 ≤ d ∧ k ≤ d))
  | .lam t => guarded k (i+1) 0 t
  | .app f a => guarded k i (d+1) f && guarded k i 0 a

theorem scanFeed {a : Fin j → Term} (h : ∀ l, guarded k i 0 (a l)) :
    guarded k i d (feed j t a) = guarded k i (d+j) t := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [feed,guarded,h,Bool.and_true,ih (a := fun l => a l.castSucc) (fun l => h _)]
    rw [show d+1+j = d+(j+1) by omega]

theorem Inline.scan (p : Inline k i ρ t u) (d : Nat) : guarded k i d t := by
  induction p generalizing d with
  | var e => simp [guarded,e]
  | lam _ ih => exact ih 0
  | app _ _ f a => simp [guarded,f,a]
  | hit _ r _ _ u args =>
    rw [scanFeed (fun l => args l 0)]
    simp [guarded,u]
    omega

theorem prepend {a : Fin j → Term} :
    feed (j+1) t (Fin.cases u a) = feed j (.app t u) a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : (fun l : Fin (j+1) => Fin.cases u a l.castSucc) =
        Fin.cases u (fun l => a l.castSucc) := by
      funext l
      cases l using Fin.cases <;> rfl
    rw [feed,e,ih,feed]
    rfl

/-- For a distinguished head, leave surplus arguments to the usual
application rule. This includes k=0, for which a first input is vital. -/
theorem headOfCount {a : Fin j → Term} (lo : 1 ≤ j) (enough : k ≤ j)
    (each : ∀ l, ∃ u, Inline k i ρ (a l) u) :
    ∃ u, Inline k i ρ (feed j (.var i) a) u := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : k < j
    · obtain ⟨_,p⟩ := ih (a := fun l => a l.castSucc) (by omega) (by omega) (fun l => each _)
      obtain ⟨_,v⟩ := each (Fin.last j)
      exact ⟨_,.app p v⟩
    · have e : a = Fin.cases (a 0) (fun l => a l.succ) := by
        funext l
        cases l using Fin.cases <;> rfl
      rw [e,prepend]
      obtain ⟨_,p⟩ := each 0
      let b := fun l : Fin j => (each l.succ).choose
      exact ⟨_,.hit (b := b) (by omega) enough p (fun l => (each l.succ).choose_spec)⟩

theorem feedInline {a : Fin j → Term} (p : Inline k i ρ t u)
    (each : ∀ l, ∃ v, Inline k i ρ (a l) v) : ∃ v, Inline k i ρ (feed j t a) v := by
  induction j with
  | zero => exact ⟨_,p⟩
  | succ j ih =>
    obtain ⟨_,f⟩ := ih (a := fun l => a l.castSucc) (fun l => each _)
    obtain ⟨_,v⟩ := each (Fin.last j)
    exact ⟨_,.app f v⟩

theorem fromCount {a : Fin j → Term} (h : guarded k i j t)
    (each : ∀ l, ∃ v, Inline k i ρ (a l) v) : ∃ v, Inline k i ρ (feed j t a) v := by
  induction t generalizing i ρ j with
  | var x =>
    by_cases e : x = i
    · subst x
      simp [guarded] at h
      exact headOfCount h.1 h.2 each
    · exact feedInline (.var e) each
  | lam t ih =>
    obtain ⟨_,p⟩ := ih (i := i+1) (ρ := liftIndex ρ) (a := fun _ : Fin 0 => ident) h
      (fun l => Fin.elim0 l)
    exact feedInline (.lam p) each
  | app f t left right =>
    rw [guarded,Bool.and_eq_true] at h
    rw [← prepend]
    apply left h.1
    intro l
    cases l using Fin.cases with
    | zero => exact right (a := fun _ : Fin 0 => ident) h.2 (fun l => Fin.elim0 l)
    | succ l => exact each l

/-- Exact membership in the domain of the syntactic rewrite. -/
theorem guardIff : guarded k i 0 t ↔ ∃ u, Inline k i ρ t u :=
  ⟨fun h => fromCount (a := fun _ : Fin 0 => ident) h (fun l => Fin.elim0 l),
   fun ⟨_,p⟩ => p.scan 0⟩

/-- Contract only the first input. No reduction is made at a newly
created redex. Values on unguarded inputs are irrelevant. -/
def rewrite (k i : Nat) (ρ : Nat → Nat) : Term → Term
  | .var h => .var (ρ h)
  | .lam t => .lam (rewrite k (i+1) (liftIndex ρ) t)
  | .app f a =>
    if f = .var i then hold k (rewrite k i ρ a)
    else .app (rewrite k i ρ f) (rewrite k i ρ a)

theorem rewriteHit {a b : Fin j → Term} (p : rewrite k i ρ t = u)
    (r : ∀ l, rewrite k i ρ (a l) = b l) :
    rewrite k i ρ (feed j (.app (.var i) t) a) = feed j (hold k u) b := by
  induction j with
  | zero => simp [feed,rewrite,p]
  | succ j ih =>
    have ne : feed j (.app (.var i) t) (fun l => a l.castSucc) ≠ .var i := by
      cases j <;> simp [feed]
    rw [feed,rewrite,if_neg ne,feed,r,ih (a := fun l => a l.castSucc)
      (b := fun l => b l.castSucc) (fun l => r _)]

theorem Inline.output (p : Inline k i ρ t u) : rewrite k i ρ t = u := by
  induction p with
  | var => rfl
  | lam _ ih => rw [rewrite,ih]
  | @app i ρ f v t w p _ ih g =>
    have ne : f ≠ .var i := by
      rintro rfl
      have := p.scan 0
      simp [guarded] at this
    rw [rewrite,if_neg ne,ih,g]
  | hit _ _ _ _ p r => exact rewriteHit p r

theorem guardedExact (h : guarded k 0 0 t) (le : k+2 ≤ n) :
    SameAt n (.app (.lam t) (first k)) (rewrite k 0 Nat.pred t) := by
  obtain ⟨_,p⟩ := (guardIff (ρ := Nat.pred)).mp h
  rw [p.output]
  exact SmallCalls.exact p le

theorem scanExamples :
    guarded 0 0 0 (.lam (.var 0)) ∧
    guarded 2 0 0 (.lam (.app (.app (.var 1) (.var 0)) (.var 2))) ∧
    guarded 0 0 0 (.var 0) = false ∧
    guarded 2 0 0 (.app (.lam (.app (.var 1) ident)) ident) = false ∧
    guarded 1 0 0 (.app (.app (.var 0) ident) (.var 0)) = false := by
  decide

end FrontierResearch.SmallCalls
