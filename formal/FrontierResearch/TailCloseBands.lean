import FrontierResearch.TailCloseSound

namespace FrontierResearch.TailClose
open Span TailDemand

/-- Starting at height a, a path to a+d crosses each band of width k+1.
The point at its start is exact. -/
def Bands (k N : Nat) (h : Nat → Nat) (a d : Nat) :=
  ∀ b, b ≤ d → ∃ i, i < N ∧ a+b ≤ h i ∧ h i ≤ a+b+k ∧ (b=0 → h i = a)

theorem Bands.extend (p : Bands k N h a d) (g : u ≤ k+1)
    (l : i < N) (e : h i = a+(u+d)) : Bands k N h a (u+d) := by
  intro b z
  by_cases v : b ≤ d
  · exact p b v
  · exact ⟨i,l,by omega,by omega,by omega⟩

/-- For d>(N−1)s the ceiling of distance divided by s would
take all N+1 values 0 through N on just N vertices. -/
theorem Bands.bound (p : Bands k N h a d) : d ≤ limit k N := by
  apply Classical.byContradiction
  intro bad
  unfold limit at bad
  let bucket (i : Nat) := (h i - a + k) / (k+1)
  have sub : List.range (N+1) ⊆ (List.range N).map bucket := by
    intro j mem
    have l := List.mem_range.mp mem
    cases j with
    | zero =>
      obtain ⟨i,f,_,_,e⟩ := p 0 (Nat.zero_le _)
      refine List.mem_map.mpr ⟨i,List.mem_range.mpr f,?_⟩
      simp [bucket,e rfl,Nat.div_eq_of_lt (Nat.lt_succ_self k)]
    | succ j =>
      have v := Nat.mul_le_mul_right (k+1) (show j ≤ N-1 by omega)
      obtain ⟨i,f,t,b,_⟩ := p (j*(k+1)+1) (by omega)
      refine List.mem_map.mpr ⟨i,List.mem_range.mpr f,?_⟩
      apply Nat.div_eq_of_lt_le
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul,Nat.succ_mul]
        omega
  have z := List.nodup_range.length_le_of_subset sub
  simp at z
  omega

end FrontierResearch.TailClose
