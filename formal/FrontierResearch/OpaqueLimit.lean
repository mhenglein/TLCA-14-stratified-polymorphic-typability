import FrontierResearch.OpaqueBarrier

namespace FrontierResearch.Opaque
open Term

/-- Any reduction preserving membership and terminating on members
must also terminate on each of these closed nonmembers. -/
theorem falsePositive (pos : 1 ≤ n) (ok : Admits n copy r)
    (bound : Bounded r k) (le : n ≤ k+1) :
    Scoped 0 (witness k) ∧ ¬ Typable n (witness k) ∧ Stops copy r (witness k) := by
  have typed := monotone (Nat.zero_le n) (contracted (only k).1)
  exact ⟨closed k,bad le,liftStop ok pos bound typed (ok.stops typed) (twiceCover 0 k)
    (substitute 0 k (single (first k)) (k := k) rfl)⟩

/-- Exactness implies both assumptions by taking one step in the
accessibility proof and applying the converse at the target. -/
theorem preserves (ok : ∀ t, Typable n t ↔ Stops copy r t) : Admits n copy r where
  stops := (ok _).mp
  forward h p := (ok _).mpr (((ok _).mp h).inv p)

/-- No effectiveness of the rules is needed. -/
theorem impossible (pos : 1 ≤ n) (copy : Bool) (bound : Bounded r m) :
    ¬ (∀ t, Typable n t ↔ Stops copy r t) := by
  intro ok
  let k := max m n
  have scale : Bounded r k := fun p a => Nat.le_trans (bound p a) (Nat.le_max_left ..)
  have v := falsePositive pos (preserves ok) scale (by unfold k; omega)
  exact v.2.1 ((ok _).mpr v.2.2)

/-- Finite lists of arbitrary application schemes have such a bound. -/
theorem limited (rs : List Rule) :
    ∃ k, Bounded (fun p => p ∈ rs) k := by
  induction rs with
  | nil => exact ⟨0,by intro p h; cases h⟩
  | cons p rs ih =>
    obtain ⟨k,q⟩ := ih
    refine ⟨max p.width k,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (q _ m) (Nat.le_max_right ..)

theorem noFinite (pos : 1 ≤ n) (copy : Bool) (rs : List Rule) :
    ¬ (∀ t, Typable n t ↔ Stops copy (fun p => p ∈ rs) t) := by
  obtain ⟨_,h⟩ := limited rs
  exact impossible pos copy h

end FrontierResearch.Opaque
