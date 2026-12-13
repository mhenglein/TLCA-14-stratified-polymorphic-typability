import FrontierResearch.BatchReplay

namespace FrontierResearch.Batch
open Ty Msg Reply

theorem valueLink {v : Val} (h : v x = v y) : v ∘ link x y = v := by
  funext z
  by_cases e : z = x
  · subst z; simp [link,h]
  simp [link,e]

theorem valueConnect {v : Val} (h : v a = v c) (g : v b = v d) :
    v ∘ connect a b c d = v := by
  have e : v (link a c b) = v (link a c d) :=
    (congrFun (valueLink h) b).trans (g.trans (congrFun (valueLink h) d).symm)
  change (v ∘ link (link a c b) (link a c d)) ∘ link a c = v
  rw [valueLink e,valueLink h]

theorem scheduleMeet (cv : Scoped v) (s0 : Valid v s)
    (live : post x (call c d) ∈ s) (z : v x = .arr (v a) (v b))
    (ih : Below v (post x (call a b) :: s)) : Runs (post x (call a b) :: s) := by
  have t : v x = .arr (v c) (v d) := s0 _ live
  obtain ⟨l,r⟩ := Ty.arr.inj (z.symm.trans t)
  apply Runs.meet live
  apply ih _ _ cv
  · rwa [validMove,valueConnect l r]
  · simp only [costMove,valueConnect l r,costCons,fee]
    have := positive (v x)
    omega

theorem activeToken (s0 : Valid v s) (h : Active s x) (e : v x = .atom k) :
    post x (token k) ∈ s := by
  obtain ⟨u,m⟩ := h
  have q := s0 _ m
  cases u <;> simp only [Holds,read,e] at q <;> try contradiction
  cases q
  exact m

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
    (ih : Below v (replay i x r y :: s)) : Runs (replay i x r y :: s) := by
  cases src : v x with
  | ref j =>
    have a : Closed (.ref j) := src ▸ cv x
    exact (Nat.not_lt_zero _ a).elim
  | atom k =>
    by_cases hit : k = i
    · subst k
      rw [src,replaceHit] at e
      apply Runs.intercept vis
      apply ih _ _ cv
      · rw [validMove,valueLink e.symm]
        exact validCons.mpr ⟨src,s0⟩
      · rw [costMove,valueLink e.symm]
        simp only [costCons,fee]
        have := positive (v x)
        omega
    have miss : depth i (v x) ≤ 0 := by simp [src,depth,Ne.symm hit]
    rw [replaceMiss miss] at e
    apply Runs.pass
    · refine ⟨k,?_⟩
      rcases vis with u|u
      · exact .inl (activeToken s0 u src)
      · exact .inr (activeToken s0 u (e.symm.trans src))
    · apply ih _ _ cv
      · rw [validMove,valueLink e.symm]
        exact validCons.mpr ⟨miss,s0⟩
      · rw [costMove,valueLink e.symm]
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

theorem schedule (cv : Scoped v) (h : Valid v s) (ih : Below v s) : Runs s := by
  by_cases bad : ∃ x u w, post x u ∈ s ∧ post x w ∈ s ∧ u ≠ w
  · obtain ⟨x,u,w,p,q,ne⟩ := bad
    have e := (show v x = read v u from h _ p).symm.trans (h _ q)
    have l := List.perm_cons_erase q
    have live := (List.mem_erase_of_ne (a := post x u) (b := post x w) (by simp [ne])).mpr p
    apply Runs.perm l
    have t := (validCons.mp ((validPerm l).mp h)).2
    cases u <;> cases w <;> simp only [read] at e <;> try contradiction
    · exact scheduleMeet cv t live (h _ q) (ih.perm l)
    · exact scheduleCompare cv t live (h _ q) (ih.perm l)
    · exact (ne (congrArg token (Ty.atom.inj e))).elim
  by_cases busy : ∃ i x r y, replay i x r y ∈ s ∧ (Active s x ∨ Active s y)
  · obtain ⟨i,x,r,y,m,b⟩ := busy
    have l := List.perm_cons_erase m
    apply Runs.perm l
    apply scheduleActive cv (validCons.mp ((validPerm l).mp h)).2 _ (h _ m)
      (ih.perm l)
    rcases b with ⟨u,z⟩ | ⟨u,z⟩
    · exact .inl ⟨u,(List.mem_erase_of_ne (by simp)).mpr z⟩
    · exact .inr ⟨u,(List.mem_erase_of_ne (by simp)).mpr z⟩
  refine .done ⟨?_,?_,h.stops,?_⟩
  · intro x u w r t
    exact Classical.byContradiction fun n => bad ⟨x,u,w,r,t,n⟩
  · intro i x r y m
    exact ⟨fun z => busy ⟨i,x,r,y,m,.inl z⟩,fun z => busy ⟨i,x,r,y,m,.inr z⟩⟩
  · intro i d x m t
    exact Nat.not_lt.mpr (show depth i (v x) ≤ d from h _ m) (h.leak t)

/-- Every valuation admits a finite run. No choice of equal channels
is made here. A collision itself forces both mergers. -/
theorem complete (c : Scoped v) (h : Valid v s) : Runs s := by
  suffices ∀ d w t, Scoped w → Valid w t → cost w t = d → Runs t from this _ v s c h rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro w t g l rfl
    exact schedule g l fun _ _ cu ok k => ih _ k _ _ cu ok rfl

theorem exactBoard : Runs s ↔ Fits s :=
  ⟨Runs.sound,fun ⟨_,c,h⟩ => complete c h⟩

end FrontierResearch.Batch
