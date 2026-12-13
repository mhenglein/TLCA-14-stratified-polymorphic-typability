import FrontierResearch.ContactCutoff

namespace FrontierResearch.Contact.Walk

/-- A bounded interval, including its final point. -/
theorem scanExact (n : Nat) (t : Term) (i d : Nat) :
    scan n t i d = true ↔ ∃ k, i ≤ k ∧ k ≤ i+d ∧ detect n k t = true := by
  induction d generalizing i with
  | zero =>
    rw [scan]
    constructor
    · exact fun h => ⟨i,Nat.le_refl _,Nat.le_refl _,h⟩
    · rintro ⟨k,l,u,h⟩
      rwa [show i = k by omega]
  | succ d ih =>
    rw [scan,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨k,l,u,h⟩)
      · exact ⟨i,Nat.le_refl _,by omega,h⟩
      · exact ⟨k,by omega,by omega,h⟩
    · rintro ⟨k,l,u,h⟩
      by_cases e : i = k
      · exact .inl (e.symm ▸ h)
      · exact .inr ⟨k,by omega,by omega,h⟩

theorem verdictRange (n : Nat) (t : Term) :
    verdict n t = true ↔ ∃ k, 1 ≤ k ∧ k ≤ cutoff n t ∧ detect n k t = true := by
  rw [verdict,scanExact,show 1 + (cutoff n t - 1) = cutoff n t by unfold cutoff; omega]

end FrontierResearch.Contact.Walk
