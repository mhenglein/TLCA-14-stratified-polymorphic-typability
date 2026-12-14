import FrontierResearch.CutRun

namespace FrontierResearch.Cut
open Monadic

/-- All conversations strictly shorter than l. The empty transcript
is included exactly when l is positive. -/
def short (q l : Nat) := (List.range l).flatMap (strings (List.finRange q))

def volume (q l : Nat) := ((List.range l).map fun i => q^i).sum

theorem shortCount (q l : Nat) : (short q l).length = volume q l := by
  simp only [short,volume,List.length_flatMap,Monadic.count,List.length_finRange]

theorem shortMem (xs : List (Fin q)) (h : xs.length < l) : xs ∈ short q l :=
  List.mem_flatMap.mpr ⟨xs.length,List.mem_range.mpr h,
    includeAll (fun _ => List.mem_finRange _) xs⟩

variable {S : Type} {p t : Party (Choice h d) S (Fin q)}

theorem messages (pos : 1 ≤ n) (le : n ≤ k+1) (ok : Decides n r k p t)
    (fast : ∀ x, ∃ ms, Trace p t x x ms ∧ ms.length ≤ L) :
    h^d ≤ volume q (L+1) := by
  rw [← shortCount]
  apply distinct pos le ok
  intro x
  obtain ⟨ms,z,e⟩ := fast x
  exact ⟨ms,shortMem _ (Nat.lt_succ_of_le e),z⟩

/-- The total deficit from charging l per word comes entirely from
transcripts shorter than l. -/
theorem charge (xs : List (List (Fin q))) (l : Nat) :
    xs.length * l ≤ (xs.map List.length).sum +
      (xs.filter (fun t => decide (t.length < l))).length * l := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,List.filter_cons]
    by_cases h : x.length < l
    · rw [if_pos (by simpa using h),List.length_cons,Nat.succ_mul]
      omega
    · rw [if_neg (by simpa using h)]
      omega

theorem half (xs : List (List (Fin q))) (nodup : xs.Nodup)
    (few : 2 * volume q l ≤ xs.length) :
    xs.length * l ≤ 2 * (xs.map List.length).sum := by
  let ys := xs.filter (fun t => decide (t.length < l))
  have sub : ys ⊆ short q l := by
    intro x h
    exact shortMem x (of_decide_eq_true (List.mem_filter.mp h).2)
  have nn : ys.Nodup := List.Pairwise.filter _ nodup
  have a := nn.length_le_of_subset sub
  rw [shortCount] at a
  have b : 2 * ys.length ≤ xs.length := by omega
  have lower := Nat.mul_le_mul_right l b
  rw [Nat.mul_assoc] at lower
  have h : xs.length*l ≤ (xs.map List.length).sum + ys.length*l := charge xs l
  omega

theorem traffic (pos : 1 ≤ n) (le : n ≤ k+1) (ok : Decides n r k p t)
    (few : 2 * volume q l ≤ h^d)
    (a : Fin (h^d) → Choice h d) (inj : ∀ i j, a i = a j → i = j)
    (f : Choice h d → List (Fin q)) (z : ∀ x, Trace p t x x (f x)) :
    h^d*l ≤ 2 * ((List.finRange (h^d)).map fun i => (f (a i)).length).sum := by
  have diff (x y : Choice h d) (e : f x = f y) : x = y :=
    separate pos le ok (e ▸ z x : Trace p t x x (f y)) (z y)
  have u : ((List.finRange (h^d)).map (f ∘ a)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e =>
      ne (inj _ _ (diff _ _ e))))
  simpa only [List.length_map,List.length_finRange,List.map_map,Function.comp_def]
    using half _ u (l := l) (by simpa using few)

end FrontierResearch.Cut
