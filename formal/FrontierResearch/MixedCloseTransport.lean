import FrontierResearch.MixedCloseRules

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

/-- Consequences of one enabled comparison. -/
structure Move (n : Nat) (r : Rule) (k : Nat) (a : Table) : Prop where
  eq : (a r.high).height = (a r.low).height + gap r k
  up : ∀ d j, r.Up n d → (a r.low).hit d j → (a r.high).hit (gap r k+d) j
  down : ∀ d j, r.Down n d → (a r.high).hit (gap r k+d) j → (a r.low).hit d j
  keep : ∀ d i j, (a r.low).hit d i → (a r.high).hit (gap r k+d) j →
    ((a r.low).long d ↔ (a r.high).long (gap r k+d))

theorem move {a : Table} {r : Rule} (h : Good n (a r.high)) (u : r.gap ≤ 1)
    (v : Agree r n a) (e : r.kind = .input → (a r.high).hit 0 k) : Move n r k a := by
  have l : gap r k ≤ (a r.high).height := by
    unfold gap
    split
    next w => simpa using (h.1.room _ _ (e w)).2
    · exact Nat.le_trans u h.2
  by_cases z : r.kind = .result
  · have w : Link n ((a r.high).drop (gap r k)) (a r.low) := by
      simpa [Agree,gap,z] using v
    have := w.eq
    simp only [Series.drop] at this
    exact ⟨by omega,fun d j t => w.back d j (t.resolve_left (fun f => f z)),
      fun d j _ => w.send d j,fun d _ j _ p => (w.keep d j p).symm⟩
  · have w : Link n (a r.low) ((a r.high).drop (gap r k)) := by
      cases y : r.kind with
      | result => contradiction
      | plain => simpa [Agree,gap,y] using v
      | input =>
        simp only [Agree,y] at v
        simpa [gap,y] using (v k (e y)).2
    have := w.eq
    simp only [Series.drop] at this
    exact ⟨by omega,fun d j _ => w.send d j,
      fun d j t => w.back d j (t.resolve_left z),fun d i _ p _ => w.keep d i p⟩

structure Solution (x : Input) (a : Table) : Prop where
  good : ∀ i, Good x.n (a i)
  slot : ∀ i, i < x.m → (a i).hit 0 (x.s i)
  fits : Fits x.n a x.rs

theorem Solution.mark (v : Solution x a) (u : TailClose.Inside 0 N x.rs)
    (p : Mark x i d j) : (a i).hit d j := by
  induction p with
  | seed h => exact v.slot _ h
  | up h _ g _ _ e w =>
    exact (move (v.good _) (u _ h).2.2 (v.fits _ h) e).up _ _ g w
  | down h _ g _ _ e w =>
    exact (move (v.good _) (u _ h).2.2 (v.fits _ h) e).down _ _ g w

end FrontierResearch.MixedClose
