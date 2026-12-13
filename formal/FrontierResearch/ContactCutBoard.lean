import FrontierResearch.ContactCutChain
import FrontierResearch.ContactTiming

namespace FrontierResearch.Contact.Cut
open Ty Fixed Msg Reply Timing Walk

theorem layersZero (a : Ty) : layers 0 a = [] := by
  induction a <;> simp_all [layers]

theorem oneMessage (pos : 1 ≤ n) (p : Proper n v) (g : Good n v m) (a : plain m) :
    ∃ R : List Nat, R.length ≤ point (callMarks n) (sendMarks n) m ∧
      ∀ {L z}, Below (labels m) z → R ⊆ L → Good n (shrink n z L ∘ v) m := by
  cases m with
  | post x u =>
    cases u with
    | call ks child k =>
      cases n with
      | zero => contradiction
      | succ n =>
        cases n with
        | zero =>
          refine ⟨[mass (v x)],Nat.le_refl _,?_⟩
          intro L z lo h
          exact callGood p g lo (by rw [layersZero]; exact List.nil_subset _) (h List.mem_cons_self)
        | succ j =>
          refine ⟨layers (j+1) (v x),?_,?_⟩
          · have := layersSize (v x) (j+1)
            change _ ≤ max 1 (2^(j+1)-1)
            omega
          intro L z lo h
          apply callGood p g lo h
          have r : layers (j+1) (.arr (v child) (v k)) ⊆ L := by
            rw [← g.2.2,viewLayers]
            exact h
          rw [← massView ks (v x),g.2.2]
          exact (coveredPair r).1
    | _ => contradiction
  | transmit ks x y => exact send p g
  | probe i d x =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro L z lo _
    exact Nat.le_trans (shrinkDepth (n := n) (L := L) (v x) (lo i List.mem_cons_self)) g
  | replay => contradiction

/-- One common cut. A larger list can also protect unrelated branches
without invalidating any of the individual message proofs. -/
theorem collect (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s) (a : Plain s) :
    ∃ R : List Nat, R.length ≤ points (callMarks n) (sendMarks n) s ∧
      ∀ {L z}, Lower s z → R ⊆ L → Strong n (shrink n z L ∘ v) s := by
  induction s with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => by simp [Strong]⟩
  | cons m s ih =>
    obtain ⟨g,r⟩ := strongCons.mp h
    obtain ⟨A,l,f⟩ := oneMessage pos p g (a _ List.mem_cons_self)
    obtain ⟨B,k,w⟩ := ih r (fun _ t => a _ (List.mem_cons_of_mem _ t))
    refine ⟨A ++ B,?_,?_⟩
    · rw [List.length_append,pointsCons]
      exact Nat.add_le_add l k
    intro L z lo cov
    obtain ⟨u,t⟩ := List.append_subset.mp cov
    exact strongCons.mpr ⟨f (lo _ List.mem_cons_self) u,
      w (fun _ q => lo _ (List.mem_cons_of_mem _ q)) t⟩

theorem feeBound (b : ∀ x, mass (v x) ≤ H) (m : Msg) :
    fee v m ≤ point 1 8 m * H := by
  cases m with
  | post x u =>
    have := b x
    cases u <;> simp only [fee,point] <;> omega
  | transmit _ x y =>
    have := b x
    have := b y
    simp only [fee,point]; omega
  | replay _ x _ y =>
    have := b x
    have := b y
    simp only [fee,point]; split <;> omega
  | probe => exact Nat.zero_le _

theorem boardCost (b : ∀ x, mass (v x) ≤ H) (s : Board) :
    cost v s ≤ points 1 8 s * H := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons m s ih =>
    rw [costCons,pointsCons,Nat.add_mul]
    exact Nat.add_le_add (feeBound b _) ih

/-- Shrink once, before the first contact. Replays need no small model. -/
theorem small (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (a : Plain s) (size : ∀ c d, points c d s ≤ bill c d t) :
    ∃ w, Proper n w ∧ Strong n w s ∧ cost w s ≤ tightBound n t := by
  obtain ⟨R,l,g⟩ := collect pos p h a
  have e := Nat.le_trans l (size _ _)
  let w := shrink n (base s) R ∘ v
  have b : ∀ x, mass (w x) ≤ 48 ^ bill (callMarks n) (sendMarks n) t :=
    fun x => shrinkMass (v x) e
  exact ⟨w,shrinkProper p,g (lowerBase s) (List.Subset.refl _),
    Nat.le_trans (boardCost b s) (Nat.mul_le_mul_right _ (size 1 8))⟩

end FrontierResearch.Contact.Cut
