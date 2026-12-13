import FrontierResearch.ContactExact
import FrontierResearch.ContactPolicy

namespace FrontierResearch.Contact
open Msg Reply

/-! ContactPolicy defines both observations on the untyped machine.
The proofs here compare those observations with the loose one-run
test and with the source judgment, in both directions.
-/

theorem Executed.finish (h : Executed n q s) : Finishes n q s := by
  induction h with
  | endRun p => exact .done p
  | @next q s a r b e p _ ih =>
    cases a with
    | job => exact .enter e (lotSize _ _) (lotSize _ _) p.1 ih
    | event =>
      obtain ⟨_,z,rfl⟩ := p.1
      exact .contact e.1 e.2 (lotSize _ _) z ih

theorem still (safe : Safe s) (h : ∀ a, ¬Enabled q s a) : Executed n q s := by
  cases q with
  | cons j t => exact (h (.job j t) (List.Perm.refl _)).elim
  | nil =>
    apply Executed.endRun (resting safe ?_)
    rintro ⟨m,t,u,p,c⟩
    exact h (.event m t u) ⟨p,c⟩

theorem Follows.execute (h : Follows n d q s) : Executed n q s := by
  induction d generalizing q s with
  | zero => exact still h.1 h.2
  | succ d ih =>
    by_cases p : ∃ a, Enabled q s a
    · obtain ⟨a,e⟩ := p
      obtain ⟨_,_,r,_,f⟩ := h.2 a e
      exact .next e r (ih f)
    exact still h.1 (fun a e => p ⟨a,e⟩)

/-- Combine all deadlines, including the cost of running pending jobs.
The result uses the single policy from ContactPolicy. -/
theorem Wins.finite (h : Wins n t) : FiniteTime n t := by
  obtain ⟨d,p⟩ := Against.live h
  exact ⟨d,positional.mpr p⟩

theorem FiniteTime.single (h : FiniteTime n t) : Executed n [initial t] [] := by
  obtain ⟨_,p⟩ := h
  exact p.execute

/-- The same policy, computed names and a single bound for all jobs
and contacts together. No closure hypothesis is needed. -/
theorem policyExact (pos : 1 ≤ n) (t : Term) : FiniteTime n t ↔ Typable n t :=
  ⟨fun h => May.sound pos h.single.finish,fun h => (strategy pos h).finite⟩

/-- A permissive trace, even with reused keys, suffices for the fixed
policy against every schedule. -/
theorem robust (pos : 1 ≤ n) (t : Term) : May n t ↔ FiniteTime n t :=
  ⟨fun h => ((schedule pos t).mp h).finite,fun h => h.single.finish⟩

theorem runExact (pos : 1 ≤ n) (t : Term) : Executed n [initial t] [] ↔ Typable n t :=
  ⟨fun h => May.sound pos h.finish,fun h => ((policyExact pos t).mpr h).single⟩

end FrontierResearch.Contact
