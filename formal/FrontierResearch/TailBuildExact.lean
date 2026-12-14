import FrontierResearch.TailBuildSupplier
import FrontierResearch.TailDemandRead

namespace FrontierResearch.TailDemand
open Ty Span

theorem Read.long (r : Read n k a t u) : u.Long k := by
  cases r <;> assumption

theorem realize {a : Fin m → Series} {Γ : List Ty} (l : p < k+1)
    (r : Read (p+2) k a t b) (c : Clean (.scope 0) Γ)
    (s : ∀ i, Γ[i.val+o]? = some (form k p (a i))) :
    Deriv (p+2) Γ (Tree.term o t) (form k p b) := by
  induction r with
  | slot _ e => exact useLink l e (.var (s _))
  | later g _ e ih =>
    rw [Tree.delayTerm]
    apply introduce (by have := g.1; omega)
    intro x _ _
    exact (useLink l e ih).shift c
  | @join b f u t v _ df _ e g ihf iht =>
    have z := df.long.1
    apply useLink l e
    by_cases h : u.hit 0
    · apply eliminate (by omega) (valid k p v) ihf
      rw [chosen,if_pos h]
      exact useLink l (g h) iht
    · apply eliminate (by omega) (valid k p v) ihf
      rw [chosen,if_neg h]
      exact iht

theorem sufficient {ts : List (Tree m)} (l : p < k+1)
    (r : Possible (p+2) k ts) : Typable (p+2) (program k ts) := by
  obtain ⟨a,h,w⟩ := r
  apply assemble (a := fun i => form k p (a i)) (by omega) (fun i => supply (h i).1 (h i).2)
  intro Γ c s t ht
  obtain ⟨b,r⟩ := w t ht
  exact ⟨_,realize l r c s⟩

/-- Intermediate equivalence. Neither a restriction on spine length
nor an assumption about which skipped inputs have witnesses is needed. -/
theorem possible_iff {ts : List (Tree m)} (pos : 2 ≤ n) (l : n ≤ k+1) :
    Typable n (program k ts) ↔ Possible n k ts := by
  obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
  exact ⟨necessary l,sufficient (by omega)⟩

end FrontierResearch.TailDemand
