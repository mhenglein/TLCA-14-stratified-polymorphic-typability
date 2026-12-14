import FrontierResearch.JointSupplyRules

namespace FrontierResearch.JointSupply
open MixedLower MixedClose

/-- Append one mark beyond all old marks. The new mark lands strictly
past the operator position at every vertex of a solution. -/
def pad (n : Nat) (a : Series) : Series :=
  ⟨a.height + n, fun d k => a.hit d k ∨ d = a.height ∧ k = n-1,
    fun d => d < a.height ∧ a.long d⟩

theorem padPresent (n) (a) : Present (pad n a) := ⟨_,_,.inr ⟨rfl,rfl⟩⟩

theorem padGood (pos : 1 ≤ n) (g : Good n a) : Good n (pad n a) := by
  refine ⟨⟨?_,?_⟩,by simp only [pad]; omega⟩
  · intro d k z
    change _ ≤ _ ∧ _ ≤ a.height + n
    rcases z with h|⟨rfl,rfl⟩
    · have := g.1.room d k h
      omega
    · omega
  · intro d k j p q h
    have lt : d < a.height := h.1
    exact g.1.same d k j (p.resolve_right fun e => (Nat.ne_of_lt lt) e.1)
      (q.resolve_right fun e => (Nat.ne_of_lt lt) e.1) h.2

theorem padLink (h : Link n a b) : Link n (pad n a) (pad n b) := by
  have e := h.eq
  refine ⟨congrArg (· + n) e,?_,?_,?_⟩
  · rintro d k (z|⟨p,q⟩)
    · exact .inl (h.send _ _ z)
    · exact .inr ⟨p.trans e,q⟩
  · rintro d k l (z|⟨p,q⟩)
    · exact .inl (h.back _ _ l z)
    · exact .inr ⟨p.trans e.symm,q⟩
  · rintro d k (z|⟨p,_⟩)
    · simp only [pad,e,h.keep d k z]
    · simp [pad,p,e]

theorem padDrop (l : j ≤ a.height) : (pad n a).drop j = pad n (a.drop j) := by
  simp only [pad,Series.drop]
  congr 1
  · omega
  · funext d k
    have : j+d = a.height ↔ d = a.height-j := by omega
    simp only [this]
  · funext d
    have : j+d < a.height ↔ d < a.height-j := by omega
    simp only [this]

theorem padAgree {r : TailClose.Rule} {a : Table} (g : ∀ i, Good n (a i))
    (l : r.gap ≤ 1) (h : Agree r n a) : Agree r n (fun i => pad n (a i)) := by
  have pos := (g r.high).2
  have gap := Nat.le_trans l pos
  cases e : r.kind with
  | plain =>
    simp only [Agree,e,padDrop gap] at h ⊢
    exact padLink h
  | result =>
    simp only [Agree,e,padDrop gap] at h ⊢
    exact padLink h
  | input =>
    simp only [Agree,e] at h ⊢
    intro k p
    have z : (a r.high).hit 0 k := Or.resolve_right p (fun e => (Nat.ne_of_lt pos) e.1)
    have w := ((g r.high).1.room 0 k z).2
    rw [Nat.zero_add] at w
    rw [padDrop w]
    exact ⟨⟨pos,(h _ z).1⟩,padLink (h _ z).2⟩

end FrontierResearch.JointSupply
