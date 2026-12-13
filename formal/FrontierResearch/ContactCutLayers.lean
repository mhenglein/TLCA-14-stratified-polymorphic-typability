import FrontierResearch.ContactCutMass
import FrontierResearch.Rigidity

namespace FrontierResearch.Contact.Cut
open Ty Fixed

/-- Record arrow weights in the first k layers. Universals cost no layer. -/
def layers (k : Nat) : Ty → List Nat
  | .arr a b => match k with
    | 0 => []
    | j+1 => mass (.arr a b) :: (layers j a ++ layers j b)
  | .all b => layers k b
  | _ => []

theorem layersSize (a : Ty) (k : Nat) : (layers k a).length < 2 ^ k := by
  induction a generalizing k with
  | atom | ref => exact Nat.pow_pos (by decide)
  | all _ ih => exact ih k
  | arr a b l r =>
    cases k with
    | zero => exact Nat.lt_succ_self _
    | succ j =>
      have := l j
      have := r j
      simp only [layers,List.length_cons,List.length_append,Nat.pow_succ]
      omega

theorem layersOpen (a : Ty) : layers k (openAt (.atom i) d a) = layers k a := by
  induction a generalizing k d with
  | atom => rfl
  | ref => rw [openAt]; split <;> rfl
  | all _ ih => exact ih
  | arr a b l r =>
    cases k with
    | zero => rfl
    | succ j =>
      have h := massOpen (.arr a b) d i
      rw [openAt] at h
      simp only [openAt,layers,h,l,r]

theorem coveredPair (h : layers (k+1) (.arr a b) ⊆ L) :
    mass (.arr a b) ∈ L ∧ layers k a ⊆ L ∧ layers k b ⊆ L := by
  simp only [layers,List.cons_subset,List.append_subset] at h
  exact h

theorem thinScope (h : a.ok (.scope d)) : (thin L z a).ok (.scope d) := by
  induction a generalizing d with
  | atom | ref => exact h
  | all _ ih => exact ih (d := d+1) h
  | arr a b l r =>
    rw [thin]; split
    · exact ⟨l h.1,r h.2⟩
    · trivial

theorem thinLevelLe (a : Ty) : (thin L z a).level d ≤ a.level d := by
  induction a generalizing d with
  | atom | ref => exact Nat.le_refl _
  | all _ ih => exact ih (d := d+1)
  | arr a b l r =>
    rw [thin]; split
    · have := l (d := d)
      have := r (d := d)
      simp only [level,forkCost]
      split <;> split <;> omega
    · exact Nat.zero_le _

/-- Reaching a reference costs one before we count any arrows. -/
theorem absent (h : (Ty.arr a b).level d ≤ 1) : (Ty.arr a b).level d = 0 := by
  simp only [level,forkCost] at *
  split at h <;> split <;> omega

theorem thinLevel (h : layers k a ⊆ L) (e : a.level d ≤ k+1) :
    (thin L z a).level d = a.level d := by
  induction a generalizing k d with
  | atom | ref => rfl
  | all _ ih => exact ih (d := d+1) h e
  | arr a b l r =>
    cases k with
    | zero => exact Nat.le_antisymm (thinLevelLe _) (by rw [absent e]; exact Nat.zero_le _)
    | succ j =>
      obtain ⟨m,p,q⟩ := coveredPair h
      obtain ⟨u,v⟩ := Batch.costLe.mp e
      rw [thin,if_pos m,level,level,l p u,r q v]

/-- We protect both sides. Substitution can change the weight of an
ancestor of the replaced reference. Below the boundary nothing changes. -/
theorem thinOpen (h : layers k a ⊆ L) (g : layers k (openAt u d a) ⊆ L)
    (e : a.level d ≤ k+1) :
    thin L z (openAt u d a) = openAt (thin L z u) d (thin L z a) := by
  induction a generalizing k d with
  | atom => rfl
  | ref => simp only [openAt,thin]; split <;> rfl
  | all _ ih => exact congrArg Ty.all (ih (d := d+1) h g e)
  | arr a b l r =>
    cases k with
    | zero =>
      have t := absent e
      rw [noHit _ _ t,noHit _ _ ((thinLevel (z := z) h e).trans t)]
    | succ j =>
      obtain ⟨m,p,q⟩ := coveredPair h
      rw [openAt] at g
      obtain ⟨m',p',q'⟩ := coveredPair g
      obtain ⟨s,t⟩ := Batch.costLe.mp e
      rw [openAt,thin,if_pos m',thin,if_pos m,openAt,l p p' s,r q q' t]

end FrontierResearch.Contact.Cut
