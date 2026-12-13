import FrontierResearch.ContactCutChain
import FrontierResearch.ContactCutoff
import FrontierResearch.ContactTiming

namespace FrontierResearch.Contact.Cut
open Ty Fixed Msg Reply Timing Walk

theorem oneMessage (pos : 1 ≤ n) (p : Proper n v) (g : Good n v m) (a : plain m) :
    ∃ R : List Nat, R.length ≤ point m * allowance n ∧
      ∀ {L z}, Below (labels m) z → R ⊆ L → Good n (shrink n z L ∘ v) m := by
  cases m with
  | post x u =>
    cases u with
    | call ks j k =>
      refine ⟨layers n (v x),?_,fun lo h => callGood pos p g lo h⟩
      have l := layersSize (v x) n
      simp only [point,allowance,Nat.one_mul,Nat.add_mul]
      omega
    | _ => contradiction
  | transmit ks x y =>
    simp only [point,Nat.one_mul]
    exact send p g
  | probe i d x =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro L z lo _
    exact Nat.le_trans (shrinkDepth (n := n) (L := L) (v x) (lo i List.mem_cons_self)) g
  | replay => contradiction

/-- One common cut. A larger list can also protect unrelated branches
without invalidating any of the individual message proofs. -/
theorem collect (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s) (a : Plain s) :
    ∃ R : List Nat, R.length ≤ points s * allowance n ∧
      ∀ {L z}, Lower s z → R ⊆ L → Strong n (shrink n z L ∘ v) s := by
  induction s with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => by simp [Strong]⟩
  | cons m s ih =>
    obtain ⟨g,r⟩ := strongCons.mp h
    obtain ⟨A,l,f⟩ := oneMessage pos p g (a _ List.mem_cons_self)
    obtain ⟨B,k,w⟩ := ih r (fun _ t => a _ (List.mem_cons_of_mem _ t))
    refine ⟨A ++ B,?_,?_⟩
    · rw [List.length_append,show points (m :: s) = point m + points s by simp [points],
        Nat.add_mul]
      exact Nat.add_le_add l k
    intro L z lo cov
    obtain ⟨u,t⟩ := List.append_subset.mp cov
    exact strongCons.mpr ⟨f (lo _ List.mem_cons_self) u,
      w (fun _ q => lo _ (List.mem_cons_of_mem _ q)) t⟩

theorem feeBound (b : ∀ x, mass (v x) ≤ H) (m : Msg) :
    fee v m ≤ 8 * point m * H := by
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
    cost v s ≤ 8 * points s * H := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons m s ih =>
    rw [costCons,show points (m :: s) = point m + points s by simp [points],
      Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (feeBound b _) ih

/-- Shrink once, before the first contact. Replays need no small model. -/
theorem small (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (a : Plain s) (size : points s ≤ 2 * N) :
    ∃ w, Proper n w ∧ Strong n w s ∧ cost w s ≤ contactBound n N := by
  obtain ⟨R,l,g⟩ := collect pos p h a
  have e := Nat.le_trans l (Nat.mul_le_mul_right (allowance n) size)
  let w := shrink n (base s) R ∘ v
  have b : ∀ x, mass (w x) ≤ 48 ^ (2 * N * allowance n) :=
    fun x => shrinkMass (v x) e
  exact ⟨w,shrinkProper p,g (lowerBase s) (List.Subset.refl _),
    Nat.le_trans (boardCost b s) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 size))⟩

end FrontierResearch.Contact.Cut
