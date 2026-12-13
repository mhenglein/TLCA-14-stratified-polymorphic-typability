import FrontierResearch.ContactStrong

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

/-- Extend a valuation by four local registers and one table. -/
def more (v : Val) (a b c d : Ty) (σ : Val) : Val
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | x+4 => if x%2 = 0 then v (x/2) else σ (x/2)

theorem moreUp : more v a b c d σ ∘ up = v := by
  funext x
  simp [Function.comp,up,more]

theorem moreCell : more v a b c d σ ∘ cell = σ := by
  funext x
  change more v a b c d σ (2*x+1+4) = σ x
  rw [more,if_neg (by omega),show (2*x+1)/2 = x by omega]

theorem extend (p : Proper n v) (h : Closed (.arr a b)) (t : Trim n (.arr a b))
    (g : Closed (.arr c d)) (r : Trim n (.arr c d)) (q : Proper n σ) :
    Proper n (more v a b c d σ) := by
  intro x
  match x with
  | 0 => exact ⟨h.1,t.1⟩
  | 1 => exact ⟨h.2,t.2⟩
  | 2 => exact ⟨g.1,r.1⟩
  | 3 => exact ⟨g.2,r.2⟩
  | x+4 => simp only [more]; split; exact p _; exact q _

def fee (v : Val) : Msg → Nat
  | post x (call _ _ _) => mass (v x)
  | transmit _ x y => 4 * (mass (v x) + mass (v y))
  | replay ks x _ y => (if ks = [] then 2 else 4) * (mass (v x) + mass (v y))
  | _ => 0

def cost (v : Val) (s : Board) := (s.map (fee v)).sum

theorem costPerm {s t : Board} (e : s.Perm t) (v : Val) :
    cost v s = cost v t := by
  induction e with
  | nil => rfl
  | cons _ _ h => simp [cost] at *; exact h
  | swap => simp [cost]; omega
  | trans _ _ l r => exact l.trans r

theorem costMove : cost v (s.map move) = cost (v ∘ up) s := by
  have go : fee v ∘ move = fee (v ∘ up) := by
    funext m
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [cost,go]

theorem costAppend : cost v (s ++ t) = cost v s + cost v t := by simp [cost]
theorem costCons : cost v (m :: s) = fee v m + cost v s := by simp [cost]

theorem costGuard : cost v (guard ks d xs) = 0 := by
  have row (i : Nat) : cost v (xs.map (fun x => probe i d x)) = 0 := by
    induction xs <;> simp_all [cost,fee]
  induction ks with
  | nil => rfl
  | cons i js ih =>
    change cost v (_ ++ guard js d xs) = 0
    rw [costAppend,row,ih]

theorem costCarriers : cost v (carriers ks) = 0 := by
  induction ks <;> simp_all [carriers,cost,fee]

theorem costTwin : cost v (twin ks r a b c d) ≤
    4 * (mass (v a) + mass (v b) + mass (v c) + mass (v d)) := by
  simp only [twin,costCons,fee,show cost v [] = 0 from rfl]
  split <;> omega

theorem costCopy (h : view ks (v x) = .arr (v a) (v b))
    (z : view js (v y) = .arr (v c) (v d)) (t : List Nat) :
    mass (v x) + mass (v y) + cost v (twin ls r a b c d) <
    (if t = [] then 2 else 4) * (mass (v x) + mass (v y)) := by
  have l := @costTwin v ls r a b c d
  have := pairMass h
  have := pairMass z
  have := positive (v x)
  split <;> omega

theorem fresh (n : Nat) (keys : List Nat) (as : List Ty)
    (h : ∀ ks, Size n ks → apart keys ks → apart ks keys → (∀ a ∈ as, Away ks a) → P ks) :
    New n P := by
  let xs := keys ++ as.map Ty.bound
  refine ⟨xs.sum+1,fun ks sz b => ?_⟩
  have small (i : Nat) (m : i ∈ xs) : i ≤ xs.sum := by
    generalize xs = ys at m ⊢
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp m with rfl | p
      · omega
      · exact Nat.le_trans (ih p) (Nat.le_add_left _ _)
  have sp : apart keys ks := by
    intro i p g
    have := small i (List.mem_append_left _ p)
    have := b i g
    omega
  refine h ks sz sp (fun _ p q => sp _ q p) (fun a m i p => depthFresh (freshAbove a ?_))
  have := small a.bound (List.mem_append_right _ (List.mem_map_of_mem m))
  have := b _ p
  omega

/-- Value-dependent bounds appear only in this construction of a winning play. -/
def Win (n : Nat) (v : Val) (u : Option Reply) (m : Msg) (s : Board) (ks : List Nat) :=
  ∃ t f, Answer n ks u m s t f ∧ ∃ w, w ∘ f = v ∧ Proper n w ∧ Strong n w t ∧ cost w t < cost v (m :: s)

end FrontierResearch.Contact
