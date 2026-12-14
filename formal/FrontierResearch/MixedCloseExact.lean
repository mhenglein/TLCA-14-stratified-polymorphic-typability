import FrontierResearch.MixedCloseBound

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

/-- Build the rows from forced facts only. The height shift supplies
room even at a slot that is never called. -/
theorem complete (u : TailClose.Inside 0 N x.rs) (l : x.m ≤ N)
    (z : ∀ i, i < x.m → x.n ≤ x.s i+1)
    (b : x.B = limit (maximum x.s x.m) N) (q : Pass x N) :
    Match x.n x.m x.s x.rs := by
  obtain ⟨h,v⟩ := heights u q.1
  let a : Table := fun i => ⟨h i,Mark x i,Need x i⟩
  have cap : ∀ {i d j}, Mark x i d j → d ≤ x.B :=
    fun w => b.symm ▸ bounded u l q.1 w
  refine ⟨a,fun i => ⟨⟨?_,fun d j k w t r => q.2 i d j k r w t⟩,
    Nat.lt_of_le_of_lt (Nat.zero_le _) (v.room i)⟩,fun _ g => Mark.seed g,?_⟩
  · intro d j w
    change Mark x i d j at w
    obtain ⟨_,_,e,_⟩ := crossed u l v w
    have := w.bound
    obtain ⟨s,g,rfl⟩ := w.origin
    exact ⟨z s g,by change d+(x.s s+1) ≤ h i; omega⟩
  · intro r y
    have eq (k) (t : Active x r k) :
        (a r.low).height = ((a r.high).drop (gap r k)).height := by
      change h r.low = h r.high - gap r k
      rw [v.eq _ _ t,Nat.add_sub_cancel]
    have send (k) (t : Active x r k) (g : r.kind ≠ .result) :
        Link x.n (a r.low) ((a r.high).drop (gap r k)) := by
      refine ⟨eq k t,fun _ _ p => Mark.up y t.2 (.inl g) (cap p) p,
        fun _ _ f p => Mark.down y t.2 (.inr f) (cap p) p,?_⟩
      intro d j p
      have w := Mark.up y t.2 (.inl g) (cap p) p
      exact ⟨fun e => Need.up t e w,fun e => Need.down t e p⟩
    unfold Agree
    cases e : r.kind with
    | input =>
      intro k t
      have w : Active x r k := ⟨y,fun _ => t⟩
      refine ⟨Need.call w e,?_⟩
      simpa only [gap,if_pos e] using send k w (by simp [e])
    | plain =>
      have w : Active x r 0 := ⟨y,by simp [e]⟩
      simpa [gap,e] using send 0 w (by simp [e])
    | result =>
      have w : Active x r 0 := ⟨y,by simp [e]⟩
      rw [← show gap r 0 = r.gap by simp [gap,e]]
      refine ⟨(eq 0 w).symm,fun _ _ p => Mark.down y w.2 (.inl e) (cap p) p,
        fun _ _ f p => Mark.up y w.2 (.inr f) (cap p) p,?_⟩
      intro d j p
      have t := Mark.down y w.2 (.inl e) (cap p) p
      exact ⟨fun m => Need.down w m t,fun m => Need.up w m p⟩

theorem exact {ts : List (Tree m)} {s : Nat → Nat}
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ s i+1) :
    Typable n (MixedPair.listTerm s ts) ↔ test n s ts := by
  have u := contained (k := 0) ts (Nat.le_refl m) (Nat.le_refl _)
  rw [MixedBuild.possible_iff pos l,matching (by omega)]
  exact ⟨sound (x := data n s ts) u,complete (x := data n s ts) u
    (Nat.le_add_right _ _) l rfl⟩

end FrontierResearch.MixedClose
