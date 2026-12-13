import FrontierResearch.ContactCertTree
import FrontierResearch.ContactWalkExact

namespace FrontierResearch.Contact.Trial
open Walk

theorem stopped (e : expand n (q,s) = none) : Finishes n q s := by
  simp only [expand] at e
  split at e
  · rename_i a
    cases q with
    | cons => contradiction
    | nil =>
      rw [children,firstEvent_eq] at e
      split at e
      · rename_i t
        apply Finishes.done (resting (readySafe a) ?_)
        rintro ⟨m,b,u,p,c⟩
        exact silent t p c
      · contradiction
  · contradiction

theorem backward (e : expand n (q,s) = some ys) (m : (r,b) ∈ ys)
    (h : Finishes n r b) : Finishes n q s := by
  simp only [expand] at e
  split at e
  · cases q with
    | cons j q =>
      rw [children] at e
      cases e
      have step := entered.mp (Option.mem_toList.mp m)
      exact .enter (.refl _) (lotSize _ _) (lotSize _ _) step h
    | nil =>
      rw [children,firstEvent_eq] at e
      split at e
      · contradiction
      · rename_i p
        cases e
        obtain ⟨v,a,w⟩ := List.mem_map.mp m
        cases w
        obtain ⟨perm,c⟩ := selected p
        obtain ⟨_,ans⟩ := actionSound c a
        exact .contact perm c (lotSize _ _) ans h
  · cases e; contradiction

theorem Hit.finishes (w : Hit (expand n) k x) : Finishes n x.1 x.2 := by
  induction w with
  | stop e => exact stopped e
  | step e m _ ih => exact backward e m ih

theorem hitSound (pos : 1 ≤ n) (w : Hit (expand n) k (start t)) : Typable n t :=
  May.sound pos w.finishes

/-- Inspection completeness is the only premise needed from the board test. -/
theorem fromRunWith (inspect : ∀ b, Safe b → ready b (b.length+1) = true)
    (a : Walk.run n k q s = true) : Hit (expand n) k (q,s) := by
  induction k generalizing q s with
  | zero => contradiction
  | succ k ih =>
    rw [Walk.run.eq_def,Bool.and_eq_true] at a
    obtain ⟨g,a⟩ := a
    have eq : expand n (q,s) = children n s q := if_pos (inspect s (readySafe g))
    cases q with
    | cons j t =>
      cases e : enter (early n s) (late n s) t s j with
      | none => simp [e] at a
      | some y =>
        obtain ⟨r,b⟩ := y
        exact .step eq (Option.mem_toList.mpr e) (ih (by simpa only [e] using a))
    | nil =>
      rw [children,firstEvent_eq] at eq
      cases e : pick s with
      | none => rw [e] at eq; exact .stop eq
      | some y =>
        obtain ⟨m,t,u⟩ := y
        simp only [e,List.any_eq_true] at a
        obtain ⟨b,w,z⟩ := a
        simp only [e] at eq
        exact .step eq (List.mem_map_of_mem w) (ih z)

end FrontierResearch.Contact.Trial
