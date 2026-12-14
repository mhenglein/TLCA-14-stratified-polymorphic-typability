import FrontierResearch.CutTraffic

namespace FrontierResearch.Cut

theorem room (base : 2 ≤ q) (i : Nat) : volume q i < q^i := by
  induction i with
  | zero => simp [volume]
  | succ i ih =>
    have e : volume q (i+1) = volume q i + q^i := by
      simp [volume,List.range_succ]
    have a := Nat.mul_le_mul_left (q^i) base
    rw [e,Nat.pow_succ]
    omega

/-- Take h=d=r=q^b. With a fixed alphabet and order the input size
is linear in d. Some positive input costs at least d*(bd-1)/2
crossings in the sum over the d cuts. -/
theorem scaled {S : Type} {p t : Fin d → Party (Choice d d) S (Fin q)}
    (base : 2 ≤ q) (units : 1 ≤ b) (scale : d = q^b)
    (pos : 1 ≤ n) (le : n ≤ k+1) (ok : ∀ i, Decides n d k (p i) (t i)) :
    ∃ a, ∀ w, (∀ i, Trace (p i) (t i) a a (w i)) →
      d*(b*d-1) ≤ 2 * crossings w := by
  have hp : 0 < d := scale.symm ▸ (Nat.pow_pos (show 0 < q by omega) : 0 < q^b)
  have prod := Nat.mul_pos units hp
  apply many pos le (Nat.pow_pos hp) _ ok
  calc
    2 * volume q (b*d-1) ≤ 2 * q^(b*d-1) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt (room base _))
    _ ≤ q * q^(b*d-1) := Nat.mul_le_mul_right _ base
    _ = q^(b*d) := by rw [Nat.mul_comm,← Nat.pow_succ,show (b*d-1).succ = b*d by omega]
    _ = d^d := by rw [Nat.pow_mul,← scale]

/-- One message can transmit a whole word if message size is free. -/
def sender (X : Type) : Party X Unit X where
  start _ := ()
  accept _ _ _ := False
  send x _ i m _ := i = none ∧ m = x

def receiver (X : Type) : Party X Unit X where
  start _ := ()
  accept y _ i := i = some y
  send _ _ _ _ _ := False

theorem direct (pos : 1 ≤ n) (le : n ≤ k+1) (h d r : Nat) :
    Decides n r k (sender (Choice h d)) (receiver _) := by
  intro x y
  rw [Pair.padded pos,or_iff_right (by omega)]
  constructor
  · rintro ⟨ms,h⟩
    cases h with
    | stop a => exact a.elim
    | pass a b =>
      cases b with
      | stop e => exact a.2.symm.trans (Option.some.inj e)
      | pass z _ => exact z.elim
  · rintro rfl
    exact ⟨[x],.pass (u := ()) ⟨rfl,rfl⟩ (.stop rfl)⟩

end FrontierResearch.Cut
