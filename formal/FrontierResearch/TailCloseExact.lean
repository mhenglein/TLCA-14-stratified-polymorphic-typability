import FrontierResearch.TailCloseBound

namespace FrontierResearch.TailClose
open Span TailDemand

/-- A consistent graph cannot use the extra step beyond the cutoff. -/
theorem bounded (u : Inside k N rs) (l : m ≤ N) (q : Span.Quiet (active n m B N rs))
    (p : Reach n m B rs i d) : d ≤ limit k N := by
  obtain ⟨h,g,v⟩ := heights u q
  obtain ⟨_,_,_,z⟩ := crossed u l g v p
  exact z.bound

theorem complete (u : Inside k N rs) (l : m ≤ N)
    (q : Span.Quiet (active n m (limit k N) N rs)) : Match n m k rs := by
  obtain ⟨h,g,v⟩ := heights u q
  let a : Assignment := fun i => ⟨h i,Reach n m (limit k N) rs i⟩
  refine ⟨a,fun i => ⟨g i,?_⟩,fun i x => .seed x,?_⟩
  · intro d p
    obtain ⟨_,_,e,_⟩ := crossed u l g v p
    change d+(k+1) ≤ h i
    omega
  · intro r y z
    have e : (a r.low).height = ((a r.high).drop r.gap).height := by
      change h r.low = h r.high - r.gap
      rw [v r y z,Nat.add_sub_cancel]
    split
    next w =>
      exact ⟨e.symm,fun _ p => .down y z (.inl w) (bounded u l q p) p,
        fun _ x p => .up y z (.inr x) (bounded u l q p) p⟩
    next w =>
      exact ⟨e,fun _ p => .up y z (.inl w) (bounded u l q p) p,
        fun _ x p => .down y z (.inr x) (bounded u l q p) p⟩

/-- No shortness condition, pair coverage, labels or guessed heights. -/
theorem exact {ts : List (Tree m)} (pos : 2 ≤ n) :
    Typable n (program k ts) ↔ test n k ts := by
  have u := contained (k := k) ts (Nat.le_refl m) (Nat.le_refl _)
  by_cases l : n ≤ k+1
  · rw [possible_iff pos l,matching]
    constructor
    · exact fun p => .inr (sound u p)
    · rintro (z | q)
      · omega
      exact complete u (Nat.le_add_right _ _) q
  · have z : k+2 ≤ n := by omega
    exact ⟨fun _ => .inl z,fun _ => upper pos (.inl z)⟩

end FrontierResearch.TailClose
