import FrontierResearch.ContactLocalRun
import FrontierResearch.ContactAddressPrice

namespace FrontierResearch.Contact.Local
open Walk Timing Trial

theorem perPrice (m : Msg) (d : Nat) : price (m,d) ≤ point 4 10 m * 10^d := by
  cases m with
  | post _ r => cases r <;> simp [price,point]
  | _ => simp [price,point]

theorem totalPrice (s : Board) (d : Nat) :
    potential (tag d s) ≤ points 4 10 s * 10^d := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons m s ih =>
    change potential ((m,d) :: tag d s) ≤ _
    rw [headPrice,pointsCons,Nat.add_mul]
    exact Nat.add_le_add (perPrice m _) ih

/-- Bound on the actual number of contact layers, including the final
inspection. The launch itself uses at most nodes t jobs. -/
def layersBound (n : Nat) (t : Term) (s : Board) :=
  bill 4 10 t * 10 ^ marks n s + 1

theorem depthBound (a : launch n t = some s) :
    remaining [Local.start n s] ≤ layersBound n t s := by
  have l := totalPrice s (marks n s)
  rw [(prices a).2] at l
  simp only [remaining,Local.start,layersBound]
  omega

theorem costs (t : Term) :
    bill 4 10 t + 2 ≤ 12 * nodes t ∧ 2 * bill 1 2 t + 1 ≤ 5 * nodes t := by
  induction t with
  | var => simp [nodes,bill]
  | lam b ih => simp only [nodes,bill]; omega
  | app f u l r => cases f <;> simp only [nodes,bill] at * <;> omega

theorem scale (n : Nat) (t : Term) :
    bill (callMarks n) (sendMarks n) t ≤ bill 1 2 t * callMarks n := by
  have e : sendMarks n ≤ 2 * callMarks n := by unfold sendMarks callMarks; omega
  induction t with
  | var => exact e
  | lam b ih => simp only [bill,Nat.add_mul,Nat.one_mul]; omega
  | app f u l r => cases f <;> simp only [bill,Nat.add_mul,Nat.one_mul] at * <;> omega

def ceiling (n N : Nat) := (12*N-2) * 10 ^ (((5*N-1)/2) * callMarks n) + 1

theorem sizeBound (a : launch n t = some s) : layersBound n t s ≤ ceiling n (nodes t) := by
  obtain ⟨l,r⟩ := costs t
  have e := marksLe n s
  rw [(prices a).2] at e
  have b := Nat.le_trans (Nat.le_trans e (scale n t)) (Nat.mul_le_mul_right (callMarks n)
    (show bill 1 2 t ≤ (5*nodes t-1)/2 by omega))
  exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) b))

theorem orderTwo (a : launch 2 t = some s) :
    remaining [Local.start 2 s] ≤ (12*nodes t-2)*10^((5*nodes t-1)/2)+1 := by
  have := Nat.le_trans (depthBound a) (sizeBound a)
  simpa only [ceiling,show callMarks 2 = 1 from rfl,Nat.mul_one] using this

end FrontierResearch.Contact.Local
