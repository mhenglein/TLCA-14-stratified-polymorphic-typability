import FrontierResearch.LateCallHeights

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve SpineBound

theorem pending (k q : Nat) (l : i < q) :
    ((front q (i+1)).result k).2 = k+q-i := by
  induction i with
  | zero =>
    have e (p) : ((pad p (.slot (low q))).result k).2 = p := by
      induction p with
      | zero => rfl
      | succ p ih => simp [pad,result,ih]
    simp only [front,result,Nat.sub_zero,e]
  | succ i ih =>
    have w := ih (by omega)
    rw [show k+q-i=k+q-(i+1)+1 by omega] at w
    rw [front,result,w]

theorem lastSkipped (k : Nat) (p : 0 < q) : ((front q q).result k).2 = k+1 := by
  cases q with
  | zero => contradiction
  | succ q => rw [pending k (q+1) (Nat.lt_succ_self _)]; omega

theorem ordinary {h : Fin m → Nat} {t : Tree m} (v : FitsMore k n h t) :
    t.Fits k h := by
  induction t with
  | slot => trivial
  | later _ ih => exact ih v
  | join _ _ a b => exact ⟨a v.1,b v.2.1,fun e => v.2.2 (.inl e)⟩

theorem original (k : Nat) (p : 0 < q) (x : Fin (q+3)) :
    Span.Quiet (graph k (test q x)) := by
  apply Pass.quiet
  refine ⟨scale k q,high k q,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | e
  · refine ⟨ordinary (initial k 2 (Nat.le_refl q)).1,True.intro,?_⟩
    rw [lastSkipped k p]
    simp
  · obtain ⟨i,ie,rfl⟩ := List.mem_map.mp e
    exact ordinary (fitsHeader k 2 (List.mem_range.mp ie))

theorem small (l : q+1 < n) (x : Fin (q+3)) : ∀ t ∈ test q x, short n t 0 := by
  have padOk (i : Fin (q+3)) (d) : short n (pad d (.slot i)) 0 := by
    induction d with
    | zero => exact show 0 < n by omega
    | succ _ ih => exact ih
  have u (i j) (h : i+j < n) : short n (front q i) j := by
    induction i generalizing j with
    | zero => exact show j < n by omega
    | succ i ih => exact ⟨ih _ (by omega),padOk _ _⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | e
  · exact ⟨u q 1 l,show 0 < n by omega⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact ⟨show 1 < n by omega,padOk _ _⟩

end FrontierResearch.LateCall
