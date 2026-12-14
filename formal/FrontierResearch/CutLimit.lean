import FrontierResearch.CutAccept

namespace FrontierResearch.Cut

/-- Entries paired with a local flag or a specified reply. -/
def questions (w : Nat) :=
  (List.finRange w).flatMap fun i =>
    (none :: (List.finRange w).map some).map (fun j => (i,j))

theorem allQuestions (z : Fin w × Option (Fin w)) : z ∈ questions w := by
  rcases z with ⟨i,j⟩
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  cases j with
  | none => exact List.mem_cons_self
  | some j => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange _))

theorem manyQuestions (w : Nat) : (questions w).length = w*(w+1) := by
  have aux (xs : List (Fin w)) :
      (xs.flatMap fun i =>
        (none :: (List.finRange w).map some).map (fun j => (i,j))).length =
        xs.length * (w+1) := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [List.length_map,List.length_cons,List.length_finRange,Nat.add_comm]
  simpa [questions] using aux (List.finRange w)

open scoped Classical in
noncomputable def bits (g : Region (Fin w) A) (m : Mode) :=
  (questions w).map fun z => decide (fact g m z)

theorem includeBits (g : Region (Fin w) A) (m : Mode) :
    bits g m ∈ Monadic.strings [false,true] (w*(w+1)) := by
  have eq : (bits g m).length = w*(w+1) := by rw [bits,List.length_map,manyQuestions]
  rw [← eq]
  apply Monadic.includeAll
  intro b
  cases b <;> simp

theorem reuse {g g' : Region (Fin w) A} {c : Outside (Fin w) B}
    (eq : bits g m = bits g' m) (h : observe g c m) : observe g' c m := by
  classical
  apply replace _ h
  intro z
  have k := List.map_inj_left.mp eq z (allQuestions z)
  exact ⟨fun p => of_decide_eq_true (k.symm.trans (decide_eq_true p)),
    fun p => of_decide_eq_true (k.trans (decide_eq_true p))⟩

/-- No limit on visit count, private movement, or persistent outside
state. Just one of the two regions must restart on each entry. -/
theorem capacity (pos : 1 ≤ n) (le : n ≤ k+1)
    (g : Choice h d → Region (Fin w) A) (c : Choice h d → Outside (Fin w) B)
    (ok : ∀ a b, observe (g a) (c b) m ↔ Typable n (Pair.program r k a b)) :
    h^d ≤ 2^(w*(w+1)) := by
  have inj (x y) (e : bits (g x) m = bits (g y) m) : x = y := by
    have z := (ok x x).mpr ((Pair.padded pos r k x x).mpr (.inr rfl))
    have passed := (ok y x).mp (reuse e z)
    exact ((Pair.padded pos _ _ _ _).mp passed |>.resolve_left (by omega)).symm
  have bound := count _ inj _ (fun x => includeBits (g x) m)
  rwa [Monadic.count,List.length_cons,List.length_cons,List.length_nil] at bound

/-- A single bit of choice at w(w+1)+1 positions suffices. -/
theorem impossible (pos : 1 ≤ n) (le : n ≤ k+1) (r : Nat) (m : Mode)
    (g : Choice 2 (w*(w+1)+1) → Region (Fin w) A)
    (c : Choice 2 (w*(w+1)+1) → Outside (Fin w) B) :
    ¬ (∀ a b, observe (g a) (c b) m ↔ Typable n (Pair.program r k a b)) := by
  intro ok
  have b := capacity pos le g c ok
  exact Nat.not_lt_of_ge b (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end FrontierResearch.Cut
