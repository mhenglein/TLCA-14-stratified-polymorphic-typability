import FrontierResearch.TailCloseAssign

namespace FrontierResearch.TailClose
open Span TailDemand

def Before (b : Nat) (a c : Assignment) := ∀ i, i < b → c i = a i

theorem put {a : Assignment} (l : ∀ i, (a i).Long k) (v : u.Long k) (b : Nat) :
    ∃ c : Assignment, Before b a c ∧ (∀ i, (c i).Long k) ∧ c b = u := by
  refine ⟨fun i => if i = b then u else a i,?_,?_,if_pos rfl⟩
  · exact fun i h => if_neg (Nat.ne_of_lt h)
  · intro i
    dsimp only
    split
    · exact v
    · exact l i

theorem fill {s : Fin m → Series} (v : Read n k s t u)
    {a : Assignment} (l : ∀ i, (a i).Long k)
    (g : m ≤ b) (w : ∀ i : Fin m, a i.val = s i) :
    ∃ c : Assignment, Before b a c ∧ (∀ i, (c i).Long k) ∧ c b = u ∧ Fits n c (rules k b t) := by
  induction v generalizing a b with
  | @slot u i h e =>
    obtain ⟨c,f,p,z⟩ := put l h b
    refine ⟨c,f,p,z,(fitsSlot _).mpr ?_⟩
    rwa [z,f _ (by omega : i.val < b),w]
  | @later u t x h _ e ih =>
    obtain ⟨c,f,p,z⟩ := put l h b
    obtain ⟨d,j,q,y,r⟩ := ih p (show m ≤ b+1 by omega) (fun i => (f _ (by omega)).trans (w i))
    have eq := (j b (by omega)).trans z
    refine ⟨d,fun i o => (j _ (by omega)).trans (f i o),q,eq,(fitsLater _).mpr ⟨?_,r⟩⟩
    rwa [eq,y]
  | @join u t x t' y h _ _ e step left right =>
    obtain ⟨c,f,p,z⟩ := put l h b
    obtain ⟨d,j,q,i,r⟩ := left p (show m ≤ b+1 by omega) (fun i => (f _ (by omega)).trans (w i))
    obtain ⟨a',j',q',i',r'⟩ := right q (show m ≤ b+1+size t by omega)
      (fun i => (j _ (by omega)).trans ((f _ (by omega)).trans (w i)))
    have eq := (j' b (by omega)).trans ((j b (by omega)).trans z)
    have := sizePos t
    have e' := (j' (b+1) (by omega)).trans i
    refine ⟨a',fun i o => (j' _ (by omega)).trans ((j _ (by omega)).trans (f i o)),q',eq,
      (fitsJoin _ _).mpr ⟨?_,?_,r.keep (ranges t (by omega) (Nat.le_refl _)) j',r'⟩⟩
    · rwa [eq,e']
    · rwa [i',e']

end FrontierResearch.TailClose
