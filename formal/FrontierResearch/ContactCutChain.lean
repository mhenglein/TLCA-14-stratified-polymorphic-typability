import FrontierResearch.ContactCutRepair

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

theorem shrinkLook (i : Nat) (m : Trim n a) (h : layers n a ⊆ L) :
    shrink n z L (look i a) = look i (shrink n z L a) := by
  cases a with
  | all b =>
    rw [shrinkAll m h,look,look]
    exact shrinkOpen True.intro h (by rw [layersOpen]; exact h) m.1.2
  | arr => simp only [look,shrink,thin]; split <;> rfl
  | _ => rfl

theorem shrinkView (ks : List Nat) (m : Trim n a) (h : layers n a ⊆ L) :
    shrink n z L (view ks a) = view ks (shrink n z L a) := by
  induction ks generalizing a with
  | nil => rfl
  | cons i ks ih =>
    have t : Trim n (look i a) := viewTrim [i] m
    rw [view,view,ih t (by rw [lookLayers]; exact h),shrinkLook i m h]

/-- Keep both endpoints and all intermediate types in one opening chain.
The last endpoint also pays for the receiver, by viewLayers. -/
theorem chain (p : Opens n a b j) (c : Closed a) (m : Trim n a) :
    ∃ R : List Nat, R.length ≤ (j+1) * (2^n-1) ∧ layers n a ⊆ R ∧ layers n b ⊆ R ∧
      ∀ {L z}, R ⊆ L → Opens n (shrink n z L a) (shrink n z L b) j := by
  induction p with
  | @nil a =>
    refine ⟨layers n a,?_,List.Subset.refl _,List.Subset.refl _,fun _ => .nil⟩
    rw [Nat.one_mul]
    have := layersSize a n
    omega
  | @step u t b j e cu mu _ ih =>
    obtain ⟨R,l,f,g,w⟩ := ih (scopeOpen c cu) (m.2.openAt cu mu)
    refine ⟨layers n t ++ R,?_,List.subset_append_left _ _,
      g.trans (List.subset_append_right _ _),?_⟩
    · rw [List.length_append,Nat.succ_mul]
      have := layersSize t n
      omega
    intro L z cov
    obtain ⟨h,r⟩ := List.append_subset.mp cov
    have ps : Proper n (shrink n z L ∘ (fun _ => u)) := shrinkProper (fun _ => ⟨cu,mu⟩)
    rw [shrinkAll m h]
    apply Opens.step (u := shrink n z L u) _ (ps 0).1 (ps 0).2
    · rw [← shrinkOpen cu h (f.trans r) e]
      exact w r
    · rw [shrinkLevel h e]
      exact e

theorem send (p : Proper n v) (g : Good n v (transmit ks x y)) :
    ∃ R : List Nat, R.length ≤ (blockLimit n+1) * (2^n-1) ∧
      ∀ {L z}, Below ks z → R ⊆ L →
        Good n (shrink n z L ∘ v) (transmit ks x y) := by
  obtain ⟨s,f,e⟩ := g
  obtain ⟨R,l,h,k,w⟩ := chain e (p x).1 (p x).2
  refine ⟨R,Nat.le_trans l (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (leadingBound (p x).2))),?_⟩
  intro L z lo cov
  rw [viewLayers] at k
  refine ⟨s,shrinkAway f lo,?_⟩
  simp only [Function.comp_apply]
  rw [shrinkLeading (p x).2 (h.trans cov),← shrinkView ks (p y).2 (k.trans cov)]
  exact w cov

theorem callGood (pos : 1 ≤ n) (p : Proper n v) (g : Good n v (post x (call ks a b)))
    (lo : Below ks z) (h : layers n (v x) ⊆ L) :
    Good n (shrink n z L ∘ v) (post x (call ks a b)) := by
  obtain ⟨s,f,e⟩ := g
  have m : mass (.arr (v a) (v b)) ∈ L := by
    have r : layers n (.arr (v a) (v b)) ⊆ L := by rw [← e,viewLayers]; exact h
    cases n with
    | zero => contradiction
    | succ => exact (coveredPair r).1
  refine ⟨s,shrinkAway f lo,?_⟩
  simp only [Function.comp_apply]
  rw [← shrinkView ks (p x).2 h,e,shrinkArr m]

end FrontierResearch.Contact.Cut
