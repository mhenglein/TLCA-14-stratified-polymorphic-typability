import FrontierResearch.MixedLowerReturn

namespace FrontierResearch.MixedLower
open Term Ty Span Shell MixedLock

def Present (a : Series) := ∃ d k, a.hit d k

theorem Read.valid (w : Read n a t b) : Valid n b := by
  cases w <;> assumption

theorem Read.present (w : Read n a t b) (h : ∀ i, Present (a i)) :
    Present b := by
  induction w with
  | @slot _ i _ l =>
    obtain ⟨d,k,v⟩ := h i
    exact ⟨d,k,l.send d k v⟩
  | later _ _ l ih =>
    obtain ⟨d,k,v⟩ := ih
    exact ⟨1+d,k,l.send d k v⟩
  | @join _ _ u _ _ _ _ _ l e ihf iht =>
    obtain ⟨d,k,v⟩ := ihf
    cases d with
    | succ d =>
      rw [Nat.add_comm] at v
      exact ⟨d,k,l.send d k v⟩
    | zero =>
      obtain ⟨d,j,p⟩ := iht
      have z : u.hit (k+1+d) j := (e k v).2.send d j p
      rw [show k+1+d=1+(k+d) by omega] at z
      exact ⟨k+d,j,l.send _ _ z⟩

theorem Read.tall (w : Read n a t b) (h : ∀ i, Present (a i)) :
    n ≤ b.height := by
  obtain ⟨d,k,v⟩ := w.present h
  obtain ⟨g,z⟩ := w.valid.room d k v
  omega

end FrontierResearch.MixedLower
