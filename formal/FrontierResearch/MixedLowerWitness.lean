import FrontierResearch.MixedLowerSeries

namespace FrontierResearch.MixedLower
open Term Ty Span Shell MixedLock

def witness (n : Nat) (a : Ty) : Series :=
  ⟨a.rightLen,fun d k => n ≤ k+1 ∧ Deriv n [] (hold d (first k)) a,
    fun d => n ≤ (field d a).rightLen⟩

theorem valid (h : Trim n a) : Valid n (witness n a) := by
  constructor
  · rintro d k ⟨l,w⟩
    have g := Grow.exposed (.refl _) w (by simp [Clean])
    rw [TailDemand.arityHeld] at g
    exact ⟨l,g⟩
  · rintro d k j ⟨l,v⟩ ⟨r,w⟩
    exact MixedLock.unique l r h v w

theorem arrow (c : Closed (.arr a b)) (t : Trim n (.arr a b)) :
    (witness n (.arr a b)).drop 1 = witness n b := by
  have e : ∀ d k, (witness n (.arr a b)).hit (1+d) k ↔ (witness n b).hit d k := by
    intro d k
    apply and_congr_right
    intro _
    exact Iff.of_eq (congrArg (fun s : TailDemand.Series => s.hit d) (TailDemand.arrow c t k))
  have m : ∀ d, (witness n (.arr a b)).long (1+d) ↔ (witness n b).long d := by
    intro d
    rw [Nat.add_comm]
    exact Iff.rfl
  exact congr (congrArg (Series.mk b.rightLen) (funext fun d => funext fun k =>
    propext (e d k))) (funext fun d => propext (m d))

theorem close (c : Closed a) (t : Trim n (.all (a.close x 0))) :
    Link n (witness n a) (witness n (.all (a.close x 0))) := by
  refine ⟨(lenClose _).symm,?_,?_,?_⟩
  · exact fun d k h => ⟨h.1,(TailDemand.close c t k).send d h.2⟩
  · exact fun d k z h => ⟨h.1,(TailDemand.close c t k).back d z h.2⟩
  · simp [witness,field,rightLen,closes,lenClose]

theorem opening (c : Closed (.all b)) (t : Trim n (.all b)) (z : n ≤ b.rightLen)
    (cu : Closed u) (tu : Trim n u) :
    Link n (witness n (.all b)) (witness n (openAt u 0 b)) := by
  have l := TailDemand.opening c t z cu tu
  refine ⟨(l 0).eq,?_,?_,?_⟩
  · exact fun d k h => ⟨h.1,(l k).send d h.2⟩
  · exact fun d k g h => ⟨h.1,(l k).back d g h.2⟩
  · rintro d k ⟨s,v⟩
    simp only [witness,field,rightLen,MixedLock.rigid s t v]

end FrontierResearch.MixedLower
