import FrontierResearch.ContactEarlyExact

namespace FrontierResearch.Contact.Early

theorem delayProfile (i k : Nat) : profile i (delay i k) = some (k,0) := by
  induction k generalizing i with
  | zero => simp [delay,profile,feed]
  | succ _ ih => simp [delay,profile,ih]

/-- D P_(k+1) is caught before any contraction whenever n ≤ k+1. -/
theorem earlyProjection (le : n ≤ k+1) : refute n 0 (.app dup (first k)) = true := by
  rw [refute,Bool.or_eq_true]
  right
  rw [barrier,Bool.or_eq_true,Bool.or_eq_true]
  left; left
  change (true && blocked n (delay 0 k)) = true
  simp [blocked,delayProfile,le]

theorem loop (n : Nat) : refute n 0 (.app dup dup) = true := by
  rw [refute,Bool.or_eq_true]
  exact .inl Clash.controls.1

theorem ordinary (pos : 1 ≤ n) : verdict n (.app ident ident) = true :=
  (exactVerdict pos _).mpr (redex _)

theorem thresholds :
    refute 2 1 (.app dup ident) = false ∧
    refute 2 0 (.app dup (first 1)) = true ∧
    refute 3 1 (.app dup (first 1)) = false ∧
    refute 2 0 (.app dup etaI) = true ∧
    refute 3 1 (.app dup etaI) = false ∧
    refute 2 1 (.app (.var 0) (.var 0)) = false := by
  decide

/-- A missed obstruction can survive one step. Two expose the loop. -/
theorem unknown :
    let t := Term.app (.app ident (.app ident dup)) dup
    refute 2 1 t = false ∧ refute 2 2 t = true ∧ ¬ Typable 2 t := by
  refine ⟨by decide,by decide,sound (k := 2) ?_⟩
  decide

end FrontierResearch.Contact.Early
