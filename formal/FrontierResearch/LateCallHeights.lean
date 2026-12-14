import FrontierResearch.LateCallFamily

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve SpineBound

def scale (k q : Nat) (i : Fin (q+3)) :=
  if i.val ≤ q then 2*(k+1)+q-i.val
  else if i.val = q+1 then k+1 else 3*(k+1)+q

theorem scaleAt (k : Nat) (l : i ≤ q) :
    scale k q (v q i) = 2*(k+1)+q-i := by
  simp [scale,v,Nat.min_eq_left l,l]

theorem scaleLow (k q : Nat) : scale k q (low q) = k+1 := by
  simp [scale,low,Nat.not_succ_le_self]

theorem fitsPad (h : Fin m → Nat) (x : Fin m) (k n d) :
    FitsMore k n h (pad d (.slot x)) := by
  induction d with
  | zero => trivial
  | succ _ ih => exact ih

theorem initial (k n : Nat) (l : i ≤ q) :
    FitsMore k n (scale k q) (front q i) ∧
      (front q i).lengthAt k (scale k q) = 2*(k+1)+q-i := by
  induction i with
  | zero =>
    refine ⟨True.intro,?_⟩
    exact scaleAt k (Nat.zero_le _)
  | succ i ih =>
    obtain ⟨a,z⟩ := ih (by omega)
    have b : FitsMore k n (scale k q) (front q (i+1)) := by
      refine ⟨a,fitsPad _ _ _ _ _,fun _ => ?_⟩
      rw [z,(LastInput.padEnough _ _ _ _).2,scaleLow]
      omega
    have w : (front q (i+1)).lengthAt k (scale k q) + 1 =
        (front q i).lengthAt k (scale k q) := dropOne b
    exact ⟨b,by omega⟩

theorem high (k q : Nat) (i : Fin (q+3)) : k+1 ≤ scale k q i := by
  unfold scale
  split
  · omega
  · split <;> omega

theorem fitsHeader (k n : Nat) (w : i < q+1) :
    FitsMore k n (scale k q) (header q i) := by
  refine ⟨True.intro,fitsPad _ _ _ _ _,fun _ => ?_⟩
  change scale k q (top q) = _
  rw [(LastInput.padEnough _ _ _ _).2,scaleAt k (by omega)]
  simp [scale,top,show ¬q+2 ≤ q by omega]
  omega

theorem lastLow (k n q : Nat) :
    FitsMore k n (scale k q) (.join (front q q) (.slot (low q))) := by
  obtain ⟨a,z⟩ := initial k n (Nat.le_refl q)
  refine ⟨a,True.intro,fun _ => ?_⟩
  change _ = scale k q (low q) + (k+1)
  rw [z,scaleLow]
  omega

theorem positive (q k : Nat) (pos : 2 ≤ n) : Typable n (program k (test q (low q))) := by
  by_cases l : n ≤ k+1
  · apply realize pos l (high k q)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | e
    · exact lastLow k n q
    · obtain ⟨i,ie,rfl⟩ := List.mem_map.mp e
      exact fitsHeader k n (List.mem_range.mp ie)
  · exact upper pos (.inl (by omega))

end FrontierResearch.LateCall
