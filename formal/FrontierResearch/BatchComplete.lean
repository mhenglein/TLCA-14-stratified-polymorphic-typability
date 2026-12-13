import FrontierResearch.BatchReplay

namespace FrontierResearch.Batch
open Ty Msg Reply

structure Fused (v : Val) (s : Board) : Prop where
  chosen : ∃ f : Nat → Nat, (∀ x y, v x = v y → f x = f y) ∧
    ∀ m ∈ s, m.move f = m

theorem Fused.copies (p : Fused v s) (h : replay i x r y ∈ s) :
    (v y = v r → y = r) ∧ (v x = v y → x = y) := by
  obtain ⟨f,eq,c⟩ := p.chosen
  have t := c _ h
  simp only [Msg.move,Msg.replay.injEq] at t
  constructor
  · exact fun a => t.2.2.2.symm.trans ((eq _ _ a).trans t.2.2.1)
  · exact fun a => t.2.1.symm.trans ((eq _ _ a).trans t.2.2.2)

theorem Fused.agree (p : Fused v s) (h : Valid v s)
    (no : ¬ ∃ x i a j b, post x (hideKey i a) ∈ s ∧ post x (hideKey j b) ∈ s ∧
        hideKey i a ≠ hideKey j b) (l : post x u ∈ s) (r : post x w ∈ s) : u = w := by
  obtain ⟨f,eq,c⟩ := p.chosen
  have a := c _ l
  have b := c _ r
  have t := (show v x = read v u from h _ l).symm.trans (h _ r)
  cases u <;> cases w <;> simp only [read] at t <;> try contradiction
  · simp only [Msg.move,Reply.move,post.injEq,call.injEq] at a b
    obtain ⟨q,g⟩ := Ty.arr.inj t
    exact call.injEq _ _ _ _ |>.mpr
      ⟨a.2.1.symm.trans ((eq _ _ q).trans b.2.1),a.2.2.symm.trans ((eq _ _ g).trans b.2.2)⟩
  · exact Classical.byContradiction fun ne => no ⟨_,_,_,_,_,l,r,ne⟩
  · exact congrArg token (Ty.atom.inj t)

theorem activeCall (s0 : Valid v s) (h : Active s x) (e : v x = .arr A B) :
    ∃ a b, post x (call a b) ∈ s := by
  obtain ⟨u,m⟩ := h
  have q := s0 _ m
  cases u <;> simp only [Holds,read,e] at q <;> try contradiction
  exact ⟨_,_,m⟩

theorem activeSeal (s0 : Valid v s) (h : Active s x) (e : v x = .all A) :
    ∃ i a, post x (hideKey i a) ∈ s := by
  obtain ⟨u,m⟩ := h
  have q := s0 _ m
  cases u <;> simp only [Holds,read,e] at q <;> try contradiction
  exact ⟨_,_,m⟩

theorem scheduleActive (cv : Scoped v) (s0 : Valid v s)
    (vis : Active s x ∨ Active s y) (e : replace i (v r) (v x) = v y)
    (eq : (v y = v r → y = r) ∧ (v x = v y → x = y))
    (ih : Below v (replay i x r y :: s)) : Runs (replay i x r y :: s) := by
  cases src : v x with
  | ref j =>
    have a : Closed (.ref j) := src ▸ cv x
    exact (Nat.not_lt_zero _ a).elim
  | atom k =>
    by_cases hit : k = i
    · subst k
      rw [src,replaceHit] at e
      obtain rfl := eq.1 e.symm
      apply Runs.intercept
      apply ih _ _ cv
      · exact validCons.mpr ⟨src,s0⟩
      simp only [costCons,fee]
      have := positive (v x)
      omega
    have miss : depth i (v x) ≤ 0 := by simp [src,depth,Ne.symm hit]
    rw [replaceMiss miss] at e
    obtain rfl := eq.2 e
    apply Runs.pass
    apply ih _ _ cv
    · exact validCons.mpr ⟨miss,s0⟩
    simp only [costCons,fee]
    have := positive (v x)
    omega
  | arr a b =>
    have dst : v y = .arr (replace i (v r) a) (replace i (v r) b) := by rw [← e,src]; rfl
    apply scheduleCalls cv s0 _ src dst rfl rfl ih
    rcases vis with m | m
    · obtain ⟨_,_,u⟩ := activeCall s0 m src
      exact ⟨_,_,.inl u⟩
    · obtain ⟨_,_,u⟩ := activeCall s0 m dst
      exact ⟨_,_,.inr u⟩
  | all a =>
    have dst : v y = .all (replace i (v r) a) := by rw [← e,src]; rfl
    apply scheduleSeals cv s0 _ src e ih
    rcases vis with m | m
    · obtain ⟨_,_,u⟩ := activeSeal s0 m src
      exact ⟨_,_,.inl u⟩
    · obtain ⟨_,_,u⟩ := activeSeal s0 m dst
      exact ⟨_,_,.inr u⟩

theorem schedule (cv : Scoped v) (h : Valid v s) (p : Fused v s) (ih : Below v s) : Runs s := by
  by_cases bad : ∃ x i a j b, post x (hideKey i a) ∈ s ∧ post x (hideKey j b) ∈ s ∧
        hideKey i a ≠ hideKey j b
  · obtain ⟨x,i,a,j,b,u,w,ne⟩ := bad
    have l := List.perm_cons_erase w
    apply Runs.perm l
    apply scheduleCompare cv ((validCons.mp ((validPerm l).mp h)).2)
      ((List.mem_erase_of_ne (a := post x (hideKey i a)) (by simp [ne])).mpr u) (h _ w) (ih.perm l)
  by_cases busy : ∃ i x r y, replay i x r y ∈ s ∧ (Active s x ∨ Active s y)
  · obtain ⟨i,x,r,y,m,b⟩ := busy
    have l := List.perm_cons_erase m
    apply Runs.perm l
    apply scheduleActive cv (validCons.mp ((validPerm l).mp h)).2 _ (h _ m)
      (p.copies m) (ih.perm l)
    rcases b with ⟨u,z⟩ | ⟨u,z⟩
    · exact .inl ⟨u,(List.mem_erase_of_ne (by simp)).mpr z⟩
    · exact .inr ⟨u,(List.mem_erase_of_ne (by simp)).mpr z⟩
  refine .done ⟨p.agree h bad,?_,h.stops,?_⟩
  · intro i x r y m
    exact ⟨fun z => busy ⟨i,x,r,y,m,.inl z⟩,fun z => busy ⟨i,x,r,y,m,.inr z⟩⟩
  · intro i d x m t
    exact Nat.not_lt.mpr (show depth i (v x) ≤ d from h _ m) (h.leak t)

/-- Every valuation admits a finite run. The strategy can merge previously
distinct addresses after any replay, including after opening a seal. -/
theorem complete (c : Scoped v) (h : Valid v s) : Runs s := by
  suffices ∀ d w t, Scoped w → Valid w t → cost w t = d → Runs t from this _ v s c h rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro w t g l rfl
    obtain ⟨f,left,eq⟩ := representatives w
    have keep (x) : f (f x) = f x := eq _ _ (congrFun left x)
    apply Runs.move (f := f)
    apply schedule g
    · rwa [validMove,left]
    · refine ⟨f,eq,?_⟩
      intro m a
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
      cases u with
      | post _ u => cases u <;> simp [Msg.move,Reply.move,keep]
      | _ => simp [Msg.move,keep]
    · intro u b cu ok k
      rw [costMove,left] at k
      exact ih _ k _ _ cu ok rfl

theorem exactBoard : Runs s ↔ Fits s :=
  ⟨Runs.sound,fun ⟨_,c,h⟩ => complete c h⟩

end FrontierResearch.Batch
