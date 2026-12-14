import FrontierResearch.JointSupplyCertificate

namespace FrontierResearch.JointSupply.Certificate
open MixedLower MixedClose

/-- Directions use the same offsets as the work queue. -/
structure Edge (n : Nat) (a : Table) (u i v j : Nat) : Prop where
  eq : (a u).height + j = (a v).height + i
  rel : Link n ((a u).drop i) ((a v).drop j)

theorem plain (h : Solution x a) (idx u v j : Nat) (g : j ≤ 1)
    (e : x.rs[idx]? = some ⟨u,v,j,.plain⟩) : Edge x.n a u 0 v j := by
  have t := h.fits _ (List.mem_of_getElem? e)
  have m := move (k := 0) (h.good _) g t (fun z => by cases z)
  refine ⟨m.eq.symm,?_⟩
  rw [Series.zero]
  exact t

theorem result (h : Solution x a) (idx u v : Nat)
    (e : x.rs[idx]? = some ⟨v,u,1,.result⟩) : Edge x.n a u 1 v 0 := by
  have t := h.fits _ (List.mem_of_getElem? e)
  have m := move (k := 0) (h.good _) (Nat.le_refl _) t (fun z => by cases z)
  refine ⟨m.eq,?_⟩
  rw [Series.zero]
  exact t

theorem input (h : Solution x a) (idx u v k : Nat)
    (e : x.rs[idx]? = some ⟨u,v,1,.input⟩) (p : (a v).hit 0 k) :
    Edge x.n a u 0 v (k+1) ∧ (a v).long 0 := by
  have t := h.fits _ (List.mem_of_getElem? e)
  have m := move (k := k) (h.good _) (Nat.le_refl _) t (fun _ => p)
  have c : Call x.n (a v) (a u) := t
  refine ⟨⟨m.eq.symm,?_⟩,(c k p).1⟩
  rw [Series.zero]
  exact (c k p).2

theorem mismatch (h : Solution x a) (u d k j : Nat) (ne : k ≠ j)
    (p : (a u).hit d k) (q : (a u).hit d j) (r : (a u).long d) : False :=
  ne ((h.good u).1.same _ _ _ p q r)

theorem arities {n m : Nat} {r : Nat → Nat}
    (v : (List.range m).all (fun i => decide (n ≤ r i+1)) = true) :
    ∀ i, i < m → n ≤ r i+1 := by
  simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq] using v

end FrontierResearch.JointSupply.Certificate
