import FrontierResearch.ContactAddressPrice
import FrontierResearch.ContactCutBoard

namespace FrontierResearch.Contact.Local
open Ty Fixed Msg Reply Cut Walk Timing

def keep (n : Nat) (v : Val) (x : Nat) :=
  if n ≤ 1 then [mass (v x)] else layers (n-1) (v x)

def weights (n : Nat) (v : Val) (s : Board) := (roots n s).flatMap (keep n v)

theorem weightCount (n : Nat) (v : Val) (s : Board) :
    (weights n v s).length ≤ marks n s := by
  unfold weights marks
  induction roots n s with
  | nil => simp
  | cons x xs ih =>
    have h : (keep n v x).length ≤ callMarks n := by
      have := layersSize (v x) (n-1)
      unfold keep callMarks
      split
      · change 1 ≤ _; omega
      · omega
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih h

theorem covered (m : Msg) (g : m ∈ s) (e : x ∈ refs n m) :
    keep n v x ⊆ weights n v s := by
  intro _ h
  exact List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨m,g,e⟩),h⟩

/-- Use a single retained set even when the same root has several roles. -/
theorem rebuild (p : Proper n v) (h : Strong n v s) (a : Plain s) :
    Strong n (shrink n (base s) (weights n v s) ∘ v) s := by
  intro m b
  have g := h m b
  have ok := a m b
  have lo := lowerBase s m b
  have cv := fun {x} (q : x ∈ refs n m) => covered (v := v) m b q
  cases m with
  | post x u =>
    cases u with
    | call ks child k =>
      have cx := cv (x := x) List.mem_cons_self
      unfold keep at cx
      by_cases small : n ≤ 1
      · rw [if_pos small] at cx
        exact callGood p g lo (by rw [show n-1 = 0 by omega,layersZero]; exact List.nil_subset _)
          (cx List.mem_cons_self)
      rw [if_neg small] at cx
      refine callGood p g lo cx ?_
      have r : layers ((n-2)+1) (.arr (v child) (v k)) ⊆ weights n v s := by
        rw [← g.2.2,viewLayers,show n-2+1 = n-1 by omega]; exact cx
      rw [← massView ks (v x),g.2.2]
      exact (coveredPair r).1
    | _ => contradiction
  | transmit ks x y =>
    have both : layers (n-1) (v x) ⊆ weights n v s ∧
        layers (n-1) (v y) ⊆ weights n v s := by
      by_cases small : n ≤ 1
      · simp [show n-1 = 0 by omega,layersZero]
      simp only [refs,if_neg small,keep] at cv
      exact ⟨cv List.mem_cons_self,cv (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    obtain ⟨sz,f,e⟩ := g
    refine ⟨sz,shrinkAway f lo,?_⟩
    simp only [Function.comp_apply]
    rw [shrinkLeading (p x).2 both.1,← shrinkView ks (p y).2 both.2]
    exact chain e (p x).1 (p x).2 (Nat.le_refl _) both.1 (by rw [viewLayers]; exact both.2)
  | probe i d x =>
    exact Nat.le_trans (shrinkDepth (n := n) (L := weights n v s) (v x) (lo i List.mem_cons_self)) g
  | replay => contradiction

theorem compressed (pos : 1 ≤ n) (h : Typable n t) :
    ∃ s v, launch n t = some s ∧ Proper n v ∧ Strong n v s ∧
      ∀ x, mass (v x) ≤ 48 ^ marks n s := by
  obtain ⟨s,v,r,p,g⟩ := launchPlan pos h
  exact ⟨s,_,r,shrinkProper p,rebuild p g (prices r).1,
    fun x => shrinkMass (v x) (weightCount _ _ _)⟩

end FrontierResearch.Contact.Local
