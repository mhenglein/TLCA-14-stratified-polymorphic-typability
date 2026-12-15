import FrontierResearch.CopiesRealize
import FrontierResearch.CopiesLower

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- A satisfying Boolean assignment gives one typing of all entries
together. The output is closed under the extra lambda. -/
theorem buildFlags {cs : List (Clause (Fin m))} (high : 3 ≤ k+1) (h : Satisfies v cs) :
    Typable (k+1) (program k cs) := by
  let p (i : Nat) := box k (if l : i < m then v ⟨i,l⟩ else false)
  have cp : ∀ i, i < m → Closed (p i) := fun _ _ => clBox _ _
  have env : Clean (.scope 0) (Word.env m p [bottom]) := by
    intro a w
    rcases List.mem_append.mp w with e | e
    · obtain ⟨i,u,rfl⟩ := List.mem_map.mp e
      exact cp i (List.mem_range.mp u)
    · obtain rfl := List.mem_singleton.mp e
      exact clBottom
  have c : ContextOK k (Word.env m p [bottom]) m := by
    refine ⟨high,env,?_⟩
    rw [Word.env,List.getElem?_append_right (by simp)]
    simp
  have s : ∀ i : Fin m, Has k (Word.env m p [bottom]) i.val (v i) := by
    intro i
    change _ = some (box k (v i))
    rw [Word.lookup i.isLt]
    simp [p,i.isLt]
  have want : Wants (k+1) (Word.env m p [bottom]) (entries k cs) := by
    rw [Wants,entries,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
    exact ⟨fun i _ => buildChecks c (s i),fun j hj => realizeClause c v s j (h j hj)⟩
  have whole := Word.abstractAll cp (buildRow (by omega) env want)
  refine ⟨[],_,by simp [Clean],.lam clBottom (Word.supply whole ?_)⟩
  intro i _
  exact Switch.monoFirst k (by simp [Clean,clBottom]) (clOffer _)

/-- A uniform translation of the three clause forms into ordinary
untyped terms. The order is one more than the number of trailing inputs. -/
theorem exactClauses (high : 3 ≤ k+1) (cs : List (Clause (Fin m))) :
    Typable (k+1) (program k cs) ↔ ∃ v, Satisfies v cs :=
  ⟨readFlags,fun ⟨_,h⟩ => buildFlags high h⟩

end FrontierResearch.Copies
