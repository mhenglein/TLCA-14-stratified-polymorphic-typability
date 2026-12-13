import FrontierResearch.MonadicPoint

namespace FrontierResearch.Monadic
open Term Binding Word

def strings (xs : List β) : Nat → List (List β)
  | 0 => [[]]
  | k+1 => xs.flatMap fun x => (strings xs k).map (List.cons x)

theorem count (xs : List β) (k : Nat) : (strings xs k).length = xs.length^k := by
  induction k with
  | zero => simp [strings]
  | succ k ih =>
    have aux (ys : List β) :
        (ys.flatMap fun x => (strings xs k).map (List.cons x)).length = xs.length^k * ys.length := by
      induction ys with
      | nil => simp
      | cons y ys h =>
        simp only [List.flatMap_cons,List.length_append,List.length_map,h,ih,
          List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
    exact aux xs

theorem includeAll {xs : List β} (p : ∀ x, x ∈ xs) (ys : List β) :
    ys ∈ strings xs ys.length := by
  induction ys with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
    rw [List.length_cons,strings]
    exact List.mem_flatMap.mpr ⟨y,p _,List.mem_map.mpr ⟨ys,ih,rfl⟩⟩

def record (s : Tree Bool → β) (k : Nat) (t : Term) :=
  (List.range (k+1)).map fun j => s (mark t j)

theorem allPoints (s : Tree Bool → β) (a : size t = k) (b : size u = k)
    (e : record s k t = record s k u) : ∀ j, s (mark t j) = s (mark u j) := by
  have inner (j : Nat) (l : j ≤ k) : s (mark t j) = s (mark u j) := by
    have eq := congrArg (fun xs => xs[j]?) e
    simpa [record,List.getElem?_eq_getElem,show j < k+1 by omega] using eq
  intro j
  by_cases le : j ≤ k
  · exact inner j le
  · rw [over (t := t) (j := j) (by omega),over (t := u) (j := j) (by omega)]
    exact inner 0 (Nat.zero_le _)

/-- One summary for no point, then one for each possible point.
This is exponential in node count at a fixed list of queries. -/
theorem limit (s : Tree Bool → β) (small : Small β) : Bounded (Replace s) := by
  obtain ⟨xs,p⟩ := small
  refine ⟨(xs.length+1)^2,Nat.pow_pos (by omega),?_⟩
  intro h d
  let k := h + 2*d + 2
  refine ⟨_,strings xs (k+1),fun f => record s k (showWord f),?_,?_,?_⟩
  · rw [count,← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ xs.length) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold k; omega))
  · intro f
    simpa [record] using includeAll p (record s k (showWord f))
  · intro f g e
    exact .piece (wordClosed (valid f)) (wordClosed (valid g))
      ((wordSize h d _).trans (wordSize h d _).symm)
      (allPoints s (wordSize h d _) (wordSize h d _) e)

/-- Even arbitrary decisions on the contextual reduction observations
fail with any fixed finite family of unary monadic questions on all
states. In particular the scope includes the initial term in full. -/
theorem noUnary (pos : 2 ≤ n) {qs : List (Tree Bool → Prop)} (ok : ∀ q ∈ qs, Query q) :
    ¬ Determines (Answers qs) n := by
  intro obs
  obtain ⟨β,b,s,keep⟩ := together ok
  exact impossible pos (Monadic.compatible s) (limit s b)
    (strengthen (fun _ _ r j => keep ((marked r).2 j)) obs)

end FrontierResearch.Monadic
