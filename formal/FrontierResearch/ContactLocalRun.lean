import FrontierResearch.ContactLocalCost
import FrontierResearch.ContactFront

namespace FrontierResearch.Contact.Local
open Trial

/-- Maximum potential across a whole frontier, plus the last inspection. -/
def remaining : List Tagged → Nat
  | [] => 0
  | x :: xs => max (potential x + 1) (remaining xs)

theorem lower (m : x ∈ xs) : potential x < remaining xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [remaining]
    rcases List.mem_cons.mp m with rfl|q
    · omega
    · have := ih q; omega

theorem upper (all : ∀ x ∈ xs, potential x < k) : remaining xs ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [remaining]
    exact Nat.max_le.mpr ⟨all a List.mem_cons_self,ih fun x m => all x (List.mem_cons_of_mem _ m)⟩

theorem layerDrop (a : advance (next n) (x::xs) = some ys) :
    remaining ys < remaining (x::xs) := by
  have nonzero := lower (xs := x::xs) List.mem_cons_self
  suffices remaining ys ≤ remaining (x::xs) - 1 by omega
  apply upper
  intro y m
  obtain ⟨_,p,_,g,f⟩ := origin a m
  have := lower p
  have := smallerStep g f
  omega

/-- Breadth first. There is no fuel argument or numerical deadline. -/
def run (n : Nat) : List Tagged → Bool
  | [] => false
  | x::xs => match _e : advance (next n) (x::xs) with
    | none => true
    | some ys => run n ys
termination_by xs => remaining xs
decreasing_by exact layerDrop _e

def start (n : Nat) (s : Board) := tag (marks n s) s

def decideTerm (n : Nat) (t : Term) : Bool :=
  match launch n t with
  | none => false
  | some s => run n [start n s]

theorem runSpec (h : remaining xs ≤ k) :
    explore (next n) k xs = if run n xs then .yes else .no := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [explore_nil,run]
    | cons x xs => rw [remaining] at h; omega
  | succ k ih =>
    cases xs with
    | nil => simp [explore_nil,run]
    | cons x xs =>
      rw [explore,run]
      cases e : advance (next n) (x::xs) with
      | none => rfl
      | some ys => exact ih (by have := layerDrop e; omega)

theorem won (h : run n [x] = true) :
    Hit (next n) (potential x + 1) x := by
  have y := runSpec (n := n) (xs := [x]) (k := potential x+1) (by simp [remaining])
  simpa [exploreYes] using (show explore (next n) (potential x+1) [x] = .yes by simp [y,h])

theorem lost (h : run n [x] = false) :
    check (next n) (potential x + 1) x = true := by
  have y := runSpec (n := n) (xs := [x]) (k := potential x+1) (by simp [remaining])
  simpa [exploreNo] using (show explore (next n) (potential x+1) [x] = .no by simp [y,h])

end FrontierResearch.Contact.Local
