import FrontierResearch.ContactCutInterior

namespace FrontierResearch.Contact.Cut
open Ty Fixed Msg Reply

theorem lookLayers (i : Nat) (a : Ty) : layers k (look i a) = layers k a := by
  cases a with
  | all b => exact layersOpen b
  | _ => rfl

theorem viewLayers (ks : List Nat) (a : Ty) : layers k (view ks a) = layers k a := by
  induction ks generalizing a with
  | nil => rfl
  | cons i ks ih => rw [view,ih,lookLayers]

theorem shrinkLook (i : Nat) (m : Trim n a) (h : layers (n-1) a ⊆ L) :
    shrink n z L (look i a) = look i (shrink n z L a) := by
  cases a with
  | all b =>
    rw [shrinkAll m h,look,look]
    exact shrinkOpen True.intro h (by rw [layersOpen]; exact h) m.1.2
  | arr => simp only [look,shrink,thin]; split <;> rfl
  | _ => rfl

theorem shrinkView (ks : List Nat) (m : Trim n a) (h : layers (n-1) a ⊆ L) :
    shrink n z L (view ks a) = view ks (shrink n z L a) := by
  induction ks generalizing a with
  | nil => rfl
  | cons i ks ih =>
    have t : Trim n (look i a) := viewTrim [i] m
    rw [view,view,ih t (by rw [lookLayers]; exact h),shrinkLook i m h]

/-- Only the two endpoints contribute to the common list. -/
theorem chain (p : Opens n a b j) (c : Closed a) (m : Trim n a) (l : j ≤ a.leading)
    (h : layers (n-1) a ⊆ L) (g : layers (n-1) b ⊆ L) :
    Opens n (shrink n z L a) (shrink n z L b) j := by
  have w := (interior (z := z) p c m (savedEnd g) l).2
  rw [interim,interim,boundary h,boundary g] at w
  exact w

theorem send (p : Proper n v) (g : Good n v (transmit ks x y)) :
    ∃ R : List Nat, R.length ≤ 2 * (2^(n-1)-1) ∧
      ∀ {L z}, Below ks z → R ⊆ L →
        Good n (shrink n z L ∘ v) (transmit ks x y) := by
  obtain ⟨s,f,e⟩ := g
  refine ⟨layers (n-1) (v x) ++ layers (n-1) (v y),?_,?_⟩
  · rw [List.length_append]
    have := layersSize (v x) (n-1)
    have := layersSize (v y) (n-1)
    omega
  intro L z lo cov
  obtain ⟨h,k⟩ := List.append_subset.mp cov
  refine ⟨s,shrinkAway f lo,?_⟩
  simp only [Function.comp_apply]
  rw [shrinkLeading (p x).2 h,← shrinkView ks (p y).2 k]
  exact chain e (p x).1 (p x).2 (Nat.le_refl _) h (by rw [viewLayers]; exact k)

theorem callGood (p : Proper n v) (g : Good n v (post x (call ks a b)))
    (lo : Below ks z) (h : layers (n-1) (v x) ⊆ L) (root : mass (v x) ∈ L) :
    Good n (shrink n z L ∘ v) (post x (call ks a b)) := by
  obtain ⟨s,f,e⟩ := g
  have m : mass (.arr (v a) (v b)) ∈ L := by
    rw [← e,massView]
    exact root
  refine ⟨s,shrinkAway f lo,?_⟩
  simp only [Function.comp_apply]
  rw [← shrinkView ks (p x).2 h,e,shrinkArr m]

end FrontierResearch.Contact.Cut
