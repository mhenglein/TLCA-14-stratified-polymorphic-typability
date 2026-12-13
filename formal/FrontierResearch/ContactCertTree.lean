import FrontierResearch.ContactCert

namespace FrontierResearch.Contact.Trial

variable {next : α → Option (List α)}

/-- One accepting branch. Its last inspection also costs one. -/
inductive Hit (next : α → Option (List α)) : Nat → α → Prop where
  | stop : next x = none → Hit next (k+1) x
  | step : next x = some ys → y ∈ ys → Hit next k y → Hit next (k+1) x

/-- A finite tree closing all choices. The empty successor list is a leaf. -/
inductive Loss (next : α → Option (List α)) : α → Prop where
  | close : next x = some ys → (∀ y ∈ ys, Loss next y) → Loss next x

theorem Loss.excludes (h : Loss next x) (w : Hit next k x) : False := by
  induction w with
  | stop t => cases h with | close u => rw [t] at u; contradiction
  | step e m _ ih =>
    cases h with
    | close u all => rw [e] at u; cases u; exact ih (all _ m)

theorem checked (a : check next d x = true) : Loss next x := by
  induction d generalizing x with
  | zero => contradiction
  | succ d ih =>
    rw [check] at a
    cases e : next x with
    | none => simp [e] at a
    | some ys =>
      simp only [e,List.all_eq_true] at a
      exact .close e fun y m => ih (a y m)

theorem Loss.certificate (h : Loss next x) :
    ∃ d, ∀ j ≥ d, check next j x = true := by
  induction h with
  | @close x ys e _ ih =>
    obtain ⟨d,u⟩ := Walk.gather (P := fun y j => check next j y = true) ys ih
    refine ⟨d+1,?_⟩
    rintro (_|j) l
    · omega
    · simp only [check,e,List.all_eq_true]
      exact u j (by omega)

theorem certificateIff (next : α → Option (List α)) (x : α) :
    (∃ d, check next d x = true) ↔ Loss next x := by
  constructor
  · rintro ⟨_,a⟩; exact checked a
  · intro h
    obtain ⟨d,u⟩ := h.certificate
    exact ⟨d,u _ (Nat.le_refl _)⟩

end FrontierResearch.Contact.Trial
