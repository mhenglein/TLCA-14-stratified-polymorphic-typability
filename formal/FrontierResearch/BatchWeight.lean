import FrontierResearch.BatchSound

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Potential for the existence of a schedule, never a runtime input. -/
def weight : Ty → Nat
  | .all a => 6 * weight a
  | .arr a b => 6 * (weight a + weight b)
  | _ => 1

theorem positive (a : Ty) : 0 < weight a := by
  induction a <;> simp only [weight] <;> omega

theorem weightClose (a : Ty) : weight (a.close i d) = weight a := by
  induction a generalizing d with
  | atom => simp only [close]; split <;> rfl
  | ref => rfl
  | arr _ _ l r => simp only [close,weight,l,r]
  | all _ ih => simp only [close,weight,ih]

def fee (v : Val) : Msg → Nat
  | post _ (token _) | probe .. => 0
  | post x _ => weight (v x)
  | replay _ x _ y => 2 * (weight (v x) + weight (v y))

def cost (v : Val) (s : Board) := (s.map (fee v)).sum

@[simp] theorem costCons : cost v (m :: s) = fee v m + cost v s := by
  simp [cost]

theorem costMove (f : Nat → Nat) (s : Board) (v : Val) :
    cost v (s.map (Msg.move f)) = cost (v ∘ f) s := by
  have h (m : Msg) : fee v (m.move f) = fee (v ∘ f) m := by
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  unfold cost
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m _ => h m)

/-- A global fusion can always choose one existing address per value. -/
theorem representatives (v : Val) :
    ∃ f : Nat → Nat, v ∘ f = v ∧ ∀ x y, v x = v y → f x = f y := by
  let pick (t : Ty) (h : ∃ x, v x = t) := Classical.choose h
  refine ⟨fun x => pick (v x) ⟨x,rfl⟩,funext fun x => ?_,?_⟩
  · exact Classical.choose_spec (show ∃ y, v y = v x from ⟨x,rfl⟩)
  · intro x y e
    dsimp only
    congr

/-- Readdress once to reserve four genuinely fresh slots for an interaction. -/
def up (x : Nat) := x+4
def more (v : Val) (a b c d : Ty) : Val
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | x+4 => v x

theorem Scoped.moreNames (h : Scoped v) (l : Closed a) (r : Closed b)
    (p : Closed c) (q : Closed d) : Scoped (more v a b c d) := by
  intro x
  match x with
  | 0 => exact l
  | 1 => exact r
  | 2 => exact p
  | 3 => exact q
  | x+4 => exact h x

def liftBoard (s : Board) := s.map (Msg.move up)

@[simp] theorem costLift : cost (more v a b c d) (liftBoard s) = cost v s :=
  costMove up s _

@[simp] theorem validLift : Valid (more v a b c d) (liftBoard s) ↔ Valid v s :=
  validMove up s _

theorem liftMem {m : Msg} (h : m ∈ s) : m.move up ∈ liftBoard s := List.mem_map_of_mem h

theorem Valid.stops (h : Valid v s) (x : Nat) : Acc (Next s) x := by
  suffices ∀ d, ∀ x, weight (v x) = d → Acc (Next s) x from this _ x rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro x rfl
    constructor
    intro y e
    apply ih _ _ _ rfl
    cases e with
    | input p | output p | inside p =>
      have q := h _ p
      simp only [Holds,read] at q
      rw [q]
      simp only [weight,weightClose]
      have t := positive (v y)
      omega

theorem Valid.leak (h : Valid v s) (q : Leak s i d x) : d < depth i (v x) := by
  induction q with
  | hit p =>
    have l := h _ p
    simp only [Holds,read] at l
    simp [l,depth]
  | input p _ ih | output p _ ih =>
    have l := h _ p
    simp only [Holds,read] at l
    rw [l,depth]
    exact Nat.lt_of_not_ge fun g => (Nat.not_le.mpr ih) (by
      have := costLe.mp g; omega)
  | inside p e _ ih =>
    have l := h _ p
    simp only [Holds,read] at l
    rw [l,depth,depthClose _ e]
    exact ih

end FrontierResearch.Batch
