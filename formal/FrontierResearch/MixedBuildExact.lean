import FrontierResearch.MixedBuildSupply

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

open Span

theorem realize {a : Fin m → Series} (g : ∀ i, Valid (p+2) (a i))
    (w : ∀ i, Present (a i)) (r : Read (p+2) a t b)
    (s : ∀ i, Γ[i.val+o]? = some (form p (row p (a i)))) :
    Deriv (p+2) Γ (Tree.term o t) (form p (row p b)) := by
  induction r generalizing Γ o with
  | slot h e => exact useLink (g _) h e (.var (s _))
  | @later b t u h r e ih =>
    have y := r.tall w
    have z := e.eq
    simp only [Series.drop] at z
    rw [Tree.term]
    apply introduce (by rw [height]; omega)
    intro x
    rw [shift]
    apply useLink r.valid (dropValid h 1) e
    apply ih
    intro i
    rw [← Nat.add_assoc]
    exact s i
  | @join b f u t v h df dt e q ihf iht =>
    have z := df.tall w
    apply useLink (dropValid df.valid 1) h e
    rw [← shift]
    apply eliminate (by rw [height]; omega) (valid p (row p v)) (ihf s)
    by_cases hs : ∃ k, u.hit 0 k
    · obtain ⟨k,d⟩ := hs
      obtain ⟨m,l⟩ := q k d
      rw [copy p df.valid d m,Nat.zero_add]
      exact useLink dt.valid (dropValid df.valid _) l (iht s)
    · rw [empty _ _ hs]
      exact iht s

theorem sufficient {ts : List (Tree m)} (h : Possible (p+2) r ts) :
    Typable (p+2) (MixedPair.listTerm r ts) := by
  obtain ⟨a,g,u⟩ := h
  let A (i : Nat) := if l : i < m then form p (row p (a ⟨i,l⟩)) else bottom
  apply MixedPair.assemble (a := A) (by omega)
  · intro i l
    simpa [A,l] using supply (g ⟨i,l⟩).1 (g ⟨i,l⟩).2
  · intro Γ s t e
    obtain ⟨b,w⟩ := u t e
    exact ⟨_,realize (fun i => (g i).1) (fun i => ⟨_,_,(g i).2⟩) w (o := 1)
      (fun i => by simpa [A] using s i.val i.isLt)⟩

theorem possible_iff {ts : List (Tree m)} {r : Nat → Nat}
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (MixedPair.listTerm r ts) ↔ Possible n r ts := by
  obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
  exact ⟨necessary l,sufficient⟩

end FrontierResearch.MixedBuild
