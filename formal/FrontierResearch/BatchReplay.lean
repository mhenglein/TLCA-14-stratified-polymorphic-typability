import FrontierResearch.BatchWeight

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Induction hypothesis at a given cost. Readdressing itself is free. -/
def Below (v : Val) (s : Board) :=
  ∀ w t, Scoped w → Valid w t → cost w t < cost v s → Runs t

theorem Below.perm {s t : Board} (h : Below v s) (p : s.Perm t) : Below v t := by
  unfold Below cost at *
  rw [← tallyPerm p]
  exact h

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

theorem expose (c : Closed (.all a)) (h : Closed r) (e : replace i r (.all a) = y) :
    ∃ j p q, i ≠ j ∧ depth j r ≤ 0 ∧ Closed p ∧ Closed q ∧
      a = p.close j 0 ∧ y = .all (q.close j 0) ∧ replace i r p = q := by
  obtain ⟨j,g⟩ := pickFresh [.atom i,a,r]
  have ne : i ≠ j := Ne.symm (show j ≠ i from g (.atom i) (by simp))
  have fr : depth j r ≤ 0 := by rw [depthFresh (g r (by simp))]; exact Nat.le_refl _
  let p := openAt (.atom j) 0 a
  have hp : Closed p := scopeOpen c True.intro
  have eq : a = p.close j 0 := (closeAfterOpen _ (g a (by simp))).symm
  refine ⟨j,p,replace i r p,ne,fr,hp,replaceScope hp h,eq,?_,rfl⟩
  rw [← e,eq]
  exact congrArg Ty.all (replaceBind _ ne fr)

@[simp] theorem moreUp : more v a b c d (up x) = v x := rfl

theorem scheduleCalls (cv : Scoped v) (s0 : Valid v s)
    (vis : ∃ a b, post x (call a b) ∈ s ∨ post y (call a b) ∈ s)
    (src : v x = .arr A B) (dst : v y = .arr C D)
    (l : replace i (v r) A = C) (t : replace i (v r) B = D)
    (ih : Below v (replay i x r y :: s)) : Runs (replay i x r y :: s) := by
  have c : Closed (.arr A B) := src ▸ cv x
  have d : Closed (.arr C D) := dst ▸ cv y
  apply Runs.move (f := up)
  change Runs (replay i (up x) (up r) (up y) :: liftBoard s)
  apply Runs.calls (a := 0) (b := 1) (c := 2) (d := 3)
  · obtain ⟨a,b,p|p⟩ := vis
    · exact ⟨up a,up b,.inl (liftMem p)⟩
    · exact ⟨up a,up b,.inr (liftMem p)⟩
  apply ih _ _ (cv.moreNames c.1 c.2 d.1 d.2)
  · simp only [validCons,validLift,Holds,read,moreUp]
    exact ⟨src,dst,l,t,s0⟩
  simp only [costCons,costLift,fee,moreUp,src,dst,weight]
  simp only [more]
  have := positive A
  omega

theorem scheduleSeals (cv : Scoped v) (s0 : Valid v s)
    (vis : ∃ k a, post x (hideKey k a) ∈ s ∨ post y (hideKey k a) ∈ s)
    (src : v x = .all A) (e : replace i (v r) (v x) = v y)
    (ih : Below v (replay i x r y :: s)) : Runs (replay i x r y :: s) := by
  rw [src] at e
  obtain ⟨j,p,q,ne,f,l,t,h,g,b⟩ := expose (src ▸ cv x) (cv r) e
  apply Runs.move (f := up)
  change Runs (replay i (up x) (up r) (up y) :: liftBoard s)
  apply Runs.seals (a := 0) (b := 1) _ ne
  · apply ih _ _ (cv.moreNames l t l t)
    · simp only [validCons,validLift,Holds,read,moreUp]
      exact ⟨src.trans (congrArg Ty.all h),g,f,b,s0⟩
    simp only [costCons,costLift,fee,moreUp,src,h,g,weight,weightClose]
    simp only [more]
    have := positive p
    omega
  · obtain ⟨k,a,m|m⟩ := vis
    · exact ⟨k,up a,.inl (liftMem m)⟩
    · exact ⟨k,up a,.inr (liftMem m)⟩

theorem scheduleCompare (cv : Scoped v) (s0 : Valid v s)
    (live : post x (hideKey i a) ∈ s) (z : v x = .all ((v b).close j 0))
    (ih : Below v (post x (hideKey j b) :: s)) : Runs (post x (hideKey j b) :: s) := by
  have t : v x = .all ((v a).close i 0) := s0 _ live
  have eq := Ty.all.inj (t.symm.trans z)
  obtain ⟨g,f⟩ := (compareKeys (cv a) (cv b)).mp eq
  apply Runs.move (f := up)
  change Runs (post (up x) (hideKey j (up b)) :: liftBoard s)
  apply Runs.compare (z := 0) (i := i) (a := up a) (liftMem live)
  have c : Closed (.atom j) := True.intro
  apply ih _ _ (cv.moreNames c c c c)
  · simp only [validCons,validLift,Holds,read,moreUp,t,depth]
    exact ⟨rfl,g,f,s0⟩
  simp only [costCons,costLift,fee,moreUp,z,weight,weightClose]
  have e := congrArg weight eq
  rw [weightClose,weightClose] at e
  have := positive (v a)
  omega

end FrontierResearch.Batch
