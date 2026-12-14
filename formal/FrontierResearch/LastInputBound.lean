import FrontierResearch.LastInputLower

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve

/-- Clear the strict interval between x and y of slot heights. -/
def clear (h : Fin m → Nat) (x y : Fin m) (i : Fin m) :=
  if h i < h y then min (h i) (h x) else h i

theorem keepLow (l : h i ≤ h x) : clear h x y i = h i := by
  simp [clear,Nat.min_eq_left l]

theorem keepHigh (l : h y ≤ h i) : clear h x y i = h i := by
  simp [clear,Nat.not_lt.mpr l]

theorem gap (l : h x < d) (u : d < h y) : ¬ marked (clear h x y) d := by
  rintro ⟨i,e⟩
  unfold clear at e
  split at e <;> omega

theorem high (g : ∀ i, k ≤ h i) (i) : k ≤ clear h x y i := by
  have a := g i
  have b := g x
  unfold clear
  split <;> omega

theorem lowerEnd {h : Fin m → Nat} {t : Tree m} (v : t.Nested)
    (p : t.Fits k h) (u : t.lengthAt k h < h x) (y) :
    t.Enough k (clear h x y) ∧ t.lengthAt k (clear h x y) = t.lengthAt k h := by
  induction v with
  | slot =>
    simp only [lengthAt,result,Nat.add_zero] at u ⊢
    exact ⟨True.intro,keepLow (Nat.le_of_lt u)⟩
  | @later t _ ih =>
    have eq (a : Fin m → Nat) : lengthAt k a (.later t) = t.lengthAt k a + 1 := by
      simp [lengthAt,result,Nat.add_assoc]
    rw [eq] at u
    obtain ⟨e,b⟩ := ih p (by omega)
    exact ⟨e,by rw [eq,eq,b]⟩
  | @take a i _ ih =>
    have z : h i = a.lengthAt k h + (k+1) := p.2.2 rfl
    have eq (b : Fin m → Nat) :
        lengthAt k b (.join (.slot i) a) = a.lengthAt k b + k := by
      simp only [lengthAt,result]
      omega
    rw [eq] at u
    obtain ⟨e,b⟩ := ih p.2.1 (by omega)
    refine ⟨⟨True.intro,e,?_⟩,by rw [eq,eq,b]⟩
    intro _
    change clear h x y i = _
    rw [keepLow (by omega),z,b]

end FrontierResearch.LastInput
