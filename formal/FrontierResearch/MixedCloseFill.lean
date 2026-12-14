import FrontierResearch.MixedCloseAssign

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

def Before (b : Nat) (a c : Table) := ∀ i, i < b → c i = a i

theorem put {a : Table} (l : ∀ i, Good n (a i)) (v : Good n u) (b : Nat) :
    ∃ c : Table, Before b a c ∧ (∀ i, Good n (c i)) ∧ c b = u := by
  refine ⟨fun i => if i = b then u else a i,?_,?_,if_pos rfl⟩
  · exact fun i h => if_neg (Nat.ne_of_lt h)
  · intro i
    dsimp only
    split
    · exact v
    · exact l i

theorem fill {s : Fin m → Series} (pos : 1 ≤ n) (p0 : ∀ i, Present (s i)) (v : Read n s t u)
    {a : Table} (l : ∀ i, Good n (a i))
    (g : m ≤ b) (w : ∀ i : Fin m, a i.val = s i) :
    ∃ c : Table, Before b a c ∧ (∀ i, Good n (c i)) ∧ c b = u ∧ Fits n c (rules 0 b t) := by
  have l0 : 0 < u.height := Nat.le_trans pos (v.tall p0)
  induction v generalizing a b with
  | @slot u i h e =>
    obtain ⟨c,f,p,z⟩ := put l ⟨h,l0⟩ b
    refine ⟨c,f,p,z,(fitsSlot _).mpr ?_⟩
    rwa [z,f _ (by omega : i.val < b),w]
  | @later u t x h t0 e ih =>
    obtain ⟨c,f,p,z⟩ := put l ⟨h,l0⟩ b
    obtain ⟨d,j,q,y,r⟩ := ih p (show m ≤ b+1 by omega) (fun i => (f _ (by omega)).trans (w i))
      (Nat.le_trans pos (t0.tall p0))
    have eq := (j b (by omega)).trans z
    refine ⟨d,fun i o => (j _ (by omega)).trans (f i o),q,eq,(fitsLater _).mpr ⟨?_,r⟩⟩
    rwa [eq,y]
  | @join u t x t' y h l1 l2 e step left right =>
    obtain ⟨c,f,p,z⟩ := put l ⟨h,l0⟩ b
    obtain ⟨d,j,q,i,r⟩ := left p (show m ≤ b+1 by omega) (fun i => (f _ (by omega)).trans (w i))
      (Nat.le_trans pos (l1.tall p0))
    obtain ⟨a',j',q',i',r'⟩ := right q (show m ≤ b+1+size t by omega)
      (fun i => (j _ (by omega)).trans ((f _ (by omega)).trans (w i)))
      (Nat.le_trans pos (l2.tall p0))
    have eq := (j' b (by omega)).trans ((j b (by omega)).trans z)
    have := sizePos t
    have e' := (j' (b+1) (by omega)).trans i
    refine ⟨a',fun i o => (j' _ (by omega)).trans ((j _ (by omega)).trans (f i o)),q',eq,
      (fitsJoin _ _).mpr ⟨?_,?_,r.keep (ranges t (by omega) (Nat.le_refl _)) j',r'⟩⟩
    · rwa [eq,e']
    · rwa [i',e']

end FrontierResearch.MixedClose
