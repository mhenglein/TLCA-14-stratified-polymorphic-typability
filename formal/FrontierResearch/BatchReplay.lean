import FrontierResearch.BatchFresh

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Only smaller boards need a response within the remaining deadline. -/
def Below (v : Val) (s : Board) (P : (Nat → Nat) → Board → Prop) :=
  ∀ w f t, w ∘ f = v → Scoped w → Valid w t → cost w t < cost v s → P f t

theorem replaceScope (c : a.ok (.scope d)) (h : Closed r) :
    (replace i r a).ok (.scope d) := by
  induction a generalizing d with
  | atom k =>
    by_cases g : i = k
    · subst k; rw [replaceHit]; exact weaken h (Nat.zero_le _)
    simp [replace,sub,put,g,ok,Guard.atomOK]
  | ref => exact c
  | arr _ _ l r => exact ⟨l c.1,r c.2⟩
  | all _ ih => exact ih c

theorem expose (c : Closed (.all a)) (h : Closed r) (e : replace i r (.all a) = y)
    (ne : i ≠ j) (fa : a.ok (.fresh j)) (fr : depth j r ≤ 0) :
    ∃ p q, Closed p ∧ Closed q ∧ a = p.close j 0 ∧
      y = .all (q.close j 0) ∧ replace i r p = q := by
  let p := openAt (.atom j) 0 a
  have hp : Closed p := scopeOpen c True.intro
  have eq : a = p.close j 0 := (closeAfterOpen _ fa).symm
  refine ⟨p,replace i r p,hp,replaceScope hp h,eq,?_,rfl⟩
  rw [← e,eq]
  exact congrArg Ty.all (replaceBind _ ne fr)

theorem moreCancel : more v a b c d ∘ up = v := rfl

@[simp] theorem moreUp : more v a b c d (up x) = v x := rfl

theorem scheduleCalls (cv : Scoped v) (s0 : Valid v s)
    (vis : ∃ a b, post x (call a b) ∈ s ∨ post y (call a b) ∈ s)
    (src : v x = .arr A B) (dst : v y = .arr C D)
    (l : replace i (v r) A = C) (t : replace i (v r) B = D)
    (ih : Below v (replay i x r y :: s) P) : Answer P none (replay i x r y) s := by
  have c : Closed (.arr A B) := src ▸ cv x
  have d : Closed (.arr C D) := dst ▸ cv y
  apply Answer.calls vis
  apply ih _ up _ moreCancel (cv.moreNames c.1 c.2 d.1 d.2)
  · simp only [validCons,validLift,Holds,read,moreUp]
    exact ⟨src,dst,l,t,s0⟩
  simp only [costCons,costLift,fee,moreUp,src,dst,weight]
  simp only [more]
  have := positive A
  omega

theorem scheduleSeals (cv : Scoped v) (s0 : Valid v s)
    (vis : ∃ k a, post x (hideKey k a) ∈ s ∨ post y (hideKey k a) ∈ s)
    (fr : ∀ u, (v u).ok (.fresh (newKey (replay i x r y :: s))))
    (src : v x = .all A) (e : replace i (v r) (v x) = v y)
    (ih : Below v (replay i x r y :: s) P) : Answer P none (replay i x r y) s := by
  let j := newKey (replay i x r y :: s)
  have ne : i ≠ j := Nat.ne_of_lt
    (newBound (s := replay i x r y :: s) (m := replay i x r y) List.mem_cons_self)
  have fa : A.ok (.fresh j) := by
    have a := fr x
    rw [src] at a
    exact a
  have f : depth j (v r) ≤ 0 := by
    rw [depthFresh (fr r)]
    exact Nat.le_refl _
  rw [src] at e
  obtain ⟨p,q,l,t,h,g,b⟩ := expose (src ▸ cv x) (cv r) e ne fa f
  apply Answer.seals vis rfl
  · apply ih _ up _ moreCancel (cv.moreNames l t l t)
    · simp only [validCons,validLift,Holds,read,moreUp]
      exact ⟨src.trans (congrArg Ty.all h),g,f,b,s0⟩
    simp only [costCons,costLift,fee,moreUp,src,h,g,weight,weightClose]
    simp only [more]
    have := positive p
    omega

theorem scheduleCompare (cv : Scoped v) (s0 : Valid v s)
    (live : post x (hideKey i a) ∈ s) (z : v x = .all ((v b).close j 0))
    (ih : Below v (post x (hideKey j b) :: s) P) :
    Answer P (some (hideKey i a)) (post x (hideKey j b)) s := by
  have t : v x = .all ((v a).close i 0) := s0 _ live
  have eq := Ty.all.inj (t.symm.trans z)
  obtain ⟨g,f⟩ := (compareKeys (cv a) (cv b)).mp eq
  apply Answer.compare live
  have c : Closed (.atom j) := True.intro
  apply ih _ up _ moreCancel (cv.moreNames c c c c)
  · simp only [validCons,validLift,Holds,read,moreUp,t,depth]
    exact ⟨rfl,g,f,s0⟩
  simp only [costCons,costLift,fee,moreUp,z,weight,weightClose]
  have e := congrArg weight eq
  rw [weightClose,weightClose] at e
  have := positive (v a)
  omega

end FrontierResearch.Batch
