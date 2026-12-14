import FrontierResearch.SmallCallsExact
import FrontierResearch.BatchOmega

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

/-- An arbitrary argument moved inside the distinguished binder. -/
theorem unaffected (t : Term) (avoid : ∀ j, π j ≠ i) (back : ∀ j, ρ (π j) = j) :
    Inline k i ρ (t.ren π) t := by
  induction t generalizing i π ρ with
  | var j =>
    have p : Inline k i ρ (.var (π j)) (.var (ρ (π j))) := .var (avoid j)
    rwa [back] at p
  | app f t l r => exact .app (l avoid back) (r avoid back)
  | lam t ih =>
    apply Inline.lam
    apply ih
    · intro j
      cases j with
      | zero => exact Nat.zero_ne_add_one _
      | succ j => exact fun h => avoid j (Nat.succ.inj h)
    · intro j
      cases j with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (back j)

theorem shifted (k : Nat) (t : Term) : Inline k 0 Nat.pred t.shift t :=
  unaffected t (fun j => Nat.succ_ne_zero j) (fun _ => rfl)

theorem one (p : Inline k i ρ t u) (l : k ≤ 1) :
    Inline k i ρ (.app (.var i) t) (hold k u) :=
  .hit (j := 0) (a := fun _ => ident) (b := fun _ => ident)
    (Nat.zero_le k) l p (fun l => Fin.elim0 l)

/-- Repeated nested uses on an arbitrary argument, including an
arbitrarily long projection. -/
theorem identities (le : 2 ≤ n) (t : Term) :
    SameAt n (.app (.lam (.app (.var 0) (.app (.var 0) t.shift))) ident) t :=
  exact (one (one (shifted 0 t) (by decide)) (by decide)) le

/-- x z and x y under λz use a local binder and a free variable. -/
theorem inside (le : 3 ≤ n) :
    SameAt n (.app (.lam (.lam (.app (.app (.var 1) (.var 0))
      (.app (.var 1) (.var 2))))) (first 1))
      (.lam (.app (Term.var 0).discard (Term.var 1).discard)) :=
  exact (k := 1) (.lam (.app (one (.var (h := 0) (by decide)) (by decide))
    (one (.var (h := 2) (by decide)) (by decide)))) le

theorem two (le : 3 ≤ n) (t u : Term) :
    SameAt n (.app (.lam (.app (.app (.var 0) t.shift) u.shift)) (first 1))
      (.app t.discard u) :=
  exact (.hit (j := 1) (a := fun _ => u.shift) (b := fun _ => u)
    (by decide) (by decide) (shifted 1 t) (fun _ => shifted 1 u)) le

/-- Deleting a skipped argument can leave a typable answer. -/
theorem ignored (le : 3 ≤ n) :
    ¬ Typable n (.app (.lam (.app (.app (.var 0) ident.shift)
      (Term.app dup dup).shift)) (first 1)) ∧ Typable n ident :=
  ⟨fun d => Batch.Omega.cannotType n (((two le ident (.app dup dup) .hole).mp d).argument),
    [],_,by simp [Clean],projectionType 0 n⟩

end FrontierResearch.SmallCalls
