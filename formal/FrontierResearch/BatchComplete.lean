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
    (ih : Below v (post x (call a b) :: s) P) : Answer P (some (call c d)) (post x (call a b)) s := by
  have t : v x = .arr (v c) (v d) := s0 _ live
  obtain ⟨l,r⟩ := Ty.arr.inj (z.symm.trans t)
  apply Answer.meet live
  apply ih _ _ _ (valueConnect l r) cv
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
    (fr : ∀ u, (v u).ok (.fresh (newKey (replay i x r y :: s))))
    (ih : Below v (replay i x r y :: s) P) : Answer P none (replay i x r y) s := by
  cases src : v x with
  | ref j =>
    have a : Closed (.ref j) := src ▸ cv x
    exact (Nat.not_lt_zero _ a).elim
  | atom k =>
    by_cases hit : k = i
    · subst k
      rw [src,replaceHit] at e
      apply Answer.intercept
      apply ih _ _ _ (valueLink e.symm) cv
      · rw [validMove,valueLink e.symm]
        exact validCons.mpr ⟨src,s0⟩
      · rw [costMove,valueLink e.symm]
        simp only [costCons,fee]
        have := positive (v x)
        omega
    have miss : depth i (v x) ≤ 0 := by simp [src,depth,Ne.symm hit]
    rw [replaceMiss miss] at e
    apply Answer.pass
    · refine ⟨k,?_⟩
      rcases vis with u|u
      · exact .inl (activeToken s0 u src)
      · exact .inr (activeToken s0 u (e.symm.trans src))
    · apply ih _ _ _ (valueLink e.symm) cv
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
    apply scheduleSeals cv s0 _ fr src e ih
    rcases vis with m | m
    · obtain ⟨_,_,u⟩ := activeSeal s0 m src
      exact ⟨_,_,.inl u⟩
    · obtain ⟨_,_,u⟩ := activeSeal s0 m dst
      exact ⟨_,_,.inr u⟩

/-- The choice of conflict, its orientation and the choice of a replay
all belong to the observer. The seal key is computed, never guessed. -/
theorem respond {P : (Nat → Nat) → Board → Prop} (cv : Scoped v) (h : Valid v s)
    (ih : ∀ w f t k, w ∘ f = free k ∘ v → Scoped w → Valid w t → cost w t < cost v s → P f t)
    (e : s.Perm (m :: t)) (d : Challenge u m t) : Answer P u m t := by
  let k := newKey (m :: t)
  let w := free k ∘ v
  have cw : Scoped w := fun x => freeClosed (cv x)
  have h0 : Valid w (m :: t) := fun z a => freeHolds ((validPerm e).mp h z a) (newBound a)
  have small : Below w (m :: t) P := by
    intro p f b a c q lt
    apply ih p f b k a c q
    have eq : cost v s = cost v (m :: t) := tallyPerm e (fee v)
    rw [eq,← freeCost (k := k) (v := v)]
    exact lt
  obtain ⟨hm,p⟩ := validCons.mp h0
  cases d with
  | @clash _ x l r a ne =>
    have f := (show w x = read w l from p _ a).symm.trans hm
    cases l <;> cases r <;> simp only [read] at f <;> try contradiction
    · exact scheduleMeet cw p a hm small
    · exact scheduleCompare cw p a hm small
    · exact (ne (congrArg token (Ty.atom.inj f))).elim
  | copy a => exact scheduleActive cw p a hm (fun _ => freeFresh _) small

theorem noAnswer (a : Answer (fun _ _ => False) u m s) : False := by
  cases a <;> contradiction

theorem byDeadline (d : Nat) (c : Scoped v) (h : Valid v s)
    (le : cost v s ≤ d) : Play d s := by
  have safe : ∀ {i b x}, probe i b x ∈ s → ¬Leak s i b x := by
    intro i b x p t
    exact Nat.not_lt.mpr (show depth i (v x) ≤ b from h _ p) (h.leak t)
  induction d generalizing s v with
  | zero =>
    apply resting h.stops safe
    rintro ⟨m,t,u,e,r⟩
    exact noAnswer (respond c h (fun _ _ _ _ _ _ _ k => by omega) e r)
  | succ d ih =>
    rw [Play]
    refine ⟨h.stops,safe,?_⟩
    intro m t u e r
    apply respond c h _ e r
    intro w _ b _ _ cw ok lt
    apply ih cw ok (by omega)
    intro i k x p z
    exact Nat.not_lt.mpr (show depth i (w x) ≤ k from ok _ p) (ok.leak z)

theorem complete (c : Scoped v) (h : Valid v s) : Runs s :=
  ⟨cost v s,byDeadline _ c h (Nat.le_refl _)⟩

theorem exactBoard : Runs s ↔ Fits s :=
  ⟨Runs.sound,fun ⟨_,c,h⟩ => complete c h⟩

end FrontierResearch.Batch
