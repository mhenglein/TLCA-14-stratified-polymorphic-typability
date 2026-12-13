import FrontierResearch.PaddingExact

namespace FrontierResearch.Padding
open Term Hide Switch Blot

theorem inputs (k : Nat) (t : Term) : Same ident 0 (body k t) := by
  have extra {f : Term} (h : Same ident 0 f) (ne : f ≠ .var 0) :
      Same ident 0 (trail k f) ∧ trail k f ≠ .var 0 := by
    induction k generalizing f with
    | zero => exact ⟨h,ne⟩
    | succ _ ih => exact ih ⟨fun e => (ne e).elim,h,isolated Nat.zero_lt_one⟩ (by simp)
  have l : Same ident 0 (.app (.var 0) ident) := ⟨fun _ => rfl,trivial,isolated Nat.zero_lt_one⟩
  obtain ⟨b,w⟩ := extra (f := .app (.app (.var 0) ident) dummy.discard)
    ⟨by simp,l,isolated (Nat.zero_lt_succ _)⟩ (by simp)
  exact ⟨by simp,⟨fun e => (w e).elim,b,isolated Nat.zero_lt_one⟩,
    by simp,l,isolated (saved t)⟩

theorem operands (k : Nat) (t : Term) :
    Scoped 0 (program k t) ∧ Final (body k t) ∧ Final (Computed.supplier k).discard := by
  obtain ⟨c,_,f,_⟩ := Computed.actions k t
  have s : Scoped 0 (Computed.supplier k) := c.2
  have u : Scoped 1 (payload t).discard :=
    (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp (saved t)) (by decide))
  have b : Scoped 1 (.app (.var 0) ident) := ⟨Nat.zero_lt_one,Nat.zero_lt_succ _⟩
  have h : Final (.app (.var 0) ident) := Final.var.app (.lam .var) rfl
  have a : Final (.app (.app (.var 0) ident) dummy.discard) :=
    h.app (.lam (.lam (.lam (.lam .var)))) rfl
  have r : Final (payload t).discard := ((payloadForm t).2.1.renamed Nat.succ).lam
  exact ⟨⟨⟨⟨closedTrail k (u := .app (.app (.var 0) ident) dummy.discard)
    ⟨b,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩,b,u⟩,s.ren (by simp)⟩,
    ((normalTrail k a rfl).app (.lam .var) (flatTrail _ rfl)).app (h.app r rfl) rfl,
    (f.renamed Nat.succ).lam⟩

theorem applyHead (k : Nat) (t p : Term) (σ : Nat → Term) :
    (useTwice k t p).subst σ = useTwice k t (p.subst σ) := by
  unfold useTwice
  rw [subst,subst,trailSub]
  change ((trail k (.app (p.subst σ) dummy.discard)).app ident).app
      ((p.subst σ).app ((payload t).discard.subst σ)) = _
  rw [(saved t).keepSub (by simp)]

/-- The first beta step produces two independent copies of the
padded supplier. Remove their separate applications to I at one. -/
theorem strict (e : Beta (program k t) p u) : Typable 1 u := by
  obtain ⟨_,b,s⟩ := operands k t
  obtain ⟨_,rfl⟩ := (onlyBeta b s).2 e
  have h := Computed.strict (k := k) (t := t) Beta.root
  change Typable 1 ((useTwice k t (.var 0)).subst (single (Computed.supplier k))) at h
  rw [applyHead] at h
  rw [body,applyHead]
  exact (congr (remove 1 (Computed.supplier k)) k t .hole).mpr h

theorem rootOnly (pos : 1 ≤ n) (ok : Sound n alarm later) (k : Nat) (t : Term) :
    Detect n alarm later (program k t) ↔
      ∃ l r, Thin 0 (.lam (body k t)) l ∧ Thin 0 (Computed.supplier k).discard r ∧ alarm l r := by
  obtain ⟨c,b,s⟩ := operands k t
  exact collapse pos ok b.lam s (inputs k t) Nat.zero_lt_one
    (monotone pos (normalOne (normalAt b.lam c.1)))
    (monotone pos (normalOne (normalAt s c.2)))
    (fun e => monotone pos (strict e))

/-- A complete detector on just this fixed-supplier family would
already decide general membership by one joint test after erasing. -/
theorem criterion (pos : 2 ≤ n) (ok : Sound n alarm later)
    (full : ∀ t, ¬ Typable n (program (n-1) t) → Detect n alarm later (program (n-1) t))
    (t : Term) :
    ¬ Typable n t ↔
      ∃ l r, Thin 0 (.lam (body (n-1) t)) l ∧
        Thin 0 (Computed.supplier (n-1)).discard r ∧ alarm l r := by
  rw [← rootOnly (by omega) ok]
  have e : Typable n (program (n-1) t) ↔ Typable n t := by
    rw [spectrum pos (by omega)]
    exact or_iff_left (by omega)
  exact ⟨fun h => full t (h ∘ e.mp),fun m h => sound (by omega) ok m (e.mpr h)⟩

theorem blind (pos : 2 ≤ n) (safe : ∀ t, Typable n t → ¬ later t) :
    ¬ Typable n (program (n-1) (.app dup dup)) ∧
    ¬ Detect n (fun _ _ => False) later (program (n-1) (.app dup dup)) := by
  constructor
  · rw [spectrum pos (by omega)]
    exact fun e => e.elim (noLoop n) (by omega)
  · have ok : Sound n (fun _ _ => False) later := ⟨fun _ _ _ => id,safe⟩
    rw [rootOnly (by omega) ok]
    simp

end FrontierResearch.Padding
