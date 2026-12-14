import FrontierResearch.JointSupplyConflict

namespace FrontierResearch.JointSupply.Balance
open MixedLower MixedClose

/-- The first closure never reads the long flag. Local readings may
disagree on it, as long as heights and *all* arity marks agree. -/
structure Same (u v : Series) : Prop where
  height : u.height = v.height
  hits : ∀ d k, u.hit d k ↔ v.hit d k

theorem same (v : Series) : Same v v := ⟨rfl,fun _ _ => Iff.rfl⟩

def Local (x : Input) (a : Table) :=
  ∀ r ∈ x.rs, ∃ b : Table, Good x.n (b r.high) ∧ Agree r x.n b ∧
    Same (a r.low) (b r.low) ∧ Same (a r.high) (b r.high)

theorem quietOf {x : Input} {a : Table} (u : TailClose.Inside 0 N x.rs)
    (seed : ∀ i, i < x.m → (a i).hit 0 (x.s i)) (w : Local x a) :
    Span.Quiet (graph x N) := by
  have contains : ∀ ⦃i d j⦄, Mark x i d j → (a i).hit d j := by
    intro i d j h
    induction h with
    | seed e => exact seed _ e
    | up e _ send _ _ op prev =>
      obtain ⟨b,g,v,l,r⟩ := w _ e
      exact (r.hits _ _).mpr ((move g (u _ e).2.2 v
        (fun t => (r.hits _ _).mp (op t))).up _ _ send ((l.hits _ _).mp prev))
    | down e _ send _ _ op prev =>
      obtain ⟨b,g,v,l,r⟩ := w _ e
      exact (l.hits _ _).mpr ((move g (u _ e).2.2 v
        (fun t => (r.hits _ _).mp (op t))).down _ _ send ((r.hits _ _).mp prev))
  have pot : ∀ i j d, graph x N i j d → (a i.val).height = (a j.val).height + d := by
    rintro i j d ⟨r,k,h,e,f,rfl⟩
    obtain ⟨b,g,v,l,t⟩ := w r h.1
    rw [e,f,t.height,l.height]
    exact (move g (u _ h.1).2.2 v (fun z => (t.hits _ _).mp (contains (h.2 z)))).eq
  intro i d p
  have := p.count (h := fun i => (a i.val).height) pot
  omega

def update (s : Fin m → Series) (a : Table) (i : Nat) :=
  if h : i < m then s ⟨i,h⟩ else a i

theorem updateAt (s : Fin m → Series) (a : Table) (i : Fin m) :
    update s a i.val = s i := dif_pos i.isLt

theorem goodUpdate {a : Table} (h : Seed n r s) (g : ∀ i, Good n (a i)) (i) :
    Good n (update s a i) := by
  unfold update
  split
  next l =>
    obtain ⟨v,w⟩ := h ⟨i,l⟩
    have := (v.room _ _ w).2
    exact ⟨v,by omega⟩
  · exact g _

/-- Two separately readable entries give balance if the two slot
assignments agree except possibly on their long flags. -/
theorem together {s t : Fin m → Series} {r : Nat → Nat} {e f : Expr m}
    (pos : 1 ≤ n) (l : Seed n r s) (q : Seed n r t) (h : ∀ i, Same (t i) (s i))
    (v : Read n s e y) (z : Read n t f w) :
    Span.Quiet (graph (JointSupply.data n r [e,f]) (m+count [e,f])) := by
  have g (_i : Nat) : Good n (⟨1,fun _ _ => False,fun _ => False⟩ : Series) :=
    ⟨⟨fun _ _ p => p.elim,fun _ _ _ p => p.elim⟩,Nat.zero_lt_one⟩
  obtain ⟨a,b,d,_,x⟩ := JointSupply.fill pos l.present v (goodUpdate l (a := fun _ =>
      ⟨1,fun _ _ => False,fun _ => False⟩) g) (ids := Fin.val) (b := m)
    (fun i => i.isLt) (updateAt _ _)
  obtain ⟨c,k,o,_,u⟩ := JointSupply.fill pos q.present z (goodUpdate q d)
    (ids := Fin.val) (b := m+size e) (fun i => by omega) (updateAt _ _)
  have pr : ∀ i, i < m+size e → Same (c i) (a i) := by
    intro i hi
    rw [k i hi]
    by_cases lt : i < m
    · rw [b _ lt,updateAt t a ⟨i,lt⟩,updateAt s _ ⟨i,lt⟩]
      exact h _
    · rw [update,dif_neg lt]
      exact same _
  apply quietOf (a := c) (JointSupply.contained [e,f] (Nat.le_refl _) (Nat.le_refl _))
  · change ∀ i, i < m → (c i).hit 0 (r i)
    intro i hi
    rw [k i (by omega),updateAt t a ⟨i,hi⟩]
    exact (q ⟨i,hi⟩).2
  · intro p hp
    change p ∈ JointSupply.forest m [e,f] at hp
    simp only [JointSupply.forest,List.append_nil,List.mem_append] at hp
    rcases hp with j|j
    · have lr := JointSupply.ranges (s := Fin.val) e (b := m) (fun i => i.isLt) (Nat.le_refl _) p j
      exact ⟨a,d _,x _ j,pr _ lr.1,pr _ lr.2.1⟩
    · exact ⟨c,o _,u _ j,same _,same _⟩

end FrontierResearch.JointSupply.Balance
