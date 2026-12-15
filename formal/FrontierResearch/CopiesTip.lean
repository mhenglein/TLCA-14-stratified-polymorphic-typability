import FrontierResearch.OverlayGate

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- The last result is the reference i, counting any internal quantifiers. -/
def Hit (i : Nat) : Ty → Prop
  | .ref j => i = j
  | .atom _ => False
  | .arr _ b => Hit i b
  | .all a => Hit (i+1) a

/-- A leading quantifier can change the end of the first argument. -/
def Moves (a : Ty) : Prop := ∃ i, i < a.leading ∧ Hit i a.input

theorem uniqueEnd (h : ends x a) (g : ends y a) : x = y := by
  induction a with
  | ref => contradiction
  | atom => exact Eq.trans h (Eq.symm g)
  | all _ ih | arr _ _ _ ih => exact ih h g

theorem noRef (c : a.ok (.scope d)) (le : d ≤ i) : ¬ Hit i a := by
  induction a generalizing d i with
  | atom => exact id
  | ref => intro e; exact Nat.not_lt_of_le le (e.symm ▸ (show _ < d from c))
  | arr _ _ _ ih => exact ih c.2 le
  | all _ ih => exact ih c (Nat.succ_le_succ le)

theorem openRef (a : Ty) (c : Closed u) (ne : i ≠ d) :
    Hit i (openAt u d a) ↔ Hit i a := by
  induction a generalizing i d with
  | atom => rfl
  | ref j =>
    rw [openAt]
    split
    · subst j; exact iff_of_false (noRef c (Nat.zero_le i)) ne
    · rfl
  | arr _ _ _ ih => exact ih ne
  | all _ ih => exact ih (fun e => ne (Nat.succ.inj e))

theorem closeEnd (h : ends x (a.close y d)) : ends x a := by
  induction a generalizing d with
  | atom => simp only [Ty.close] at h; split at h <;> first | contradiction | exact h
  | ref => contradiction
  | all _ ih | arr _ _ _ ih => exact ih h

theorem closeRef (h : Hit i (a.close x d)) :
    Hit i a ∨ i = d ∧ ends x a := by
  induction a generalizing i d with
  | atom z =>
    simp only [Ty.close] at h
    split at h
    · subst z; exact Or.inr ⟨h,rfl⟩
    · contradiction
  | ref => exact .inl h
  | arr _ _ _ ih => exact ih h
  | all _ ih =>
    rcases ih (i := i+1) (d := d+1) h with m | ⟨e,f⟩
    · exact .inl m
    · exact .inr ⟨Nat.succ.inj e,f⟩

theorem endOpen (a : Ty) (no : ¬ Hit d a) (u : Ty) :
    (openAt u d a).rightLen = a.rightLen ∧
      ∀ x, ends x (openAt u d a) → ends x a := by
  induction a generalizing d with
  | atom => exact ⟨rfl,fun _ h => h⟩
  | ref i =>
    rw [openAt,if_neg (show d ≠ i from no)]
    exact ⟨rfl,fun _ h => h⟩
  | all _ ih => exact ih no
  | arr _ _ _ ih =>
    obtain ⟨l,h⟩ := ih (d := d) no
    exact ⟨congrArg Nat.succ l,h⟩

theorem inputOpened (a : Ty) (p : 0 < a.rightLen) :
    (openAt u d a).input = openAt u (d + a.leading) a.input ∧
    (openAt u d a).leading = a.leading := by
  induction a generalizing d with
  | ref | atom => cases p
  | arr => exact ⟨rfl,rfl⟩
  | all _ ih =>
    obtain ⟨e,l⟩ := ih (d := d+1) p
    rw [openAt,input,leading,leading,e,l,input,Nat.succ_add,Nat.add_succ]
    exact ⟨rfl,rfl⟩

theorem inputClosed (a : Ty) (x d) :
    (a.close x d).input = a.input.close x (d + a.leading) := by
  induction a generalizing d with
  | ref | arr => rfl
  | atom => simp only [Ty.close,leading,input]; split <;> rfl
  | all _ ih =>
    rw [Ty.close,input,ih,leading,input,Nat.succ_add,Nat.add_succ]

theorem movesOpen (p : 0 < a.rightLen) (c : Closed u) :
    Moves (openAt u d a) ↔ Moves a := by
  obtain ⟨e,l⟩ := inputOpened (u := u) (d := d) a p
  unfold Moves
  rw [e,l]
  exact exists_congr fun i => and_congr_right fun h => openRef _ c (by omega)

/-- An unmarked domain has the same length and retains any observed
terminal free atom through arbitrary choices of leading instances. -/
theorem still (o : Opens n a b j) (p : 0 < a.rightLen) (no : ¬ Moves a) :
    b.input.rightLen = a.input.rightLen ∧
    ∀ x, ends x b.input → ends x a.input := by
  induction o with
  | nil => exact ⟨rfl,fun _ e => e⟩
  | @step u t _ _ _ c _ _ ih =>
    have l : 0 < t.rightLen := p
    obtain ⟨e,r⟩ := inputOpened (u := u) (d := 0) t l
    rw [Nat.zero_add] at e
    have old : ¬ Hit t.leading t.input := fun h => no ⟨_,Nat.lt_succ_self _,h⟩
    obtain ⟨m,f⟩ := endOpen _ old u
    have short : ¬ Moves t := by
      rintro ⟨i,g,z⟩
      exact no ⟨i,Nat.lt_succ_of_lt g,z⟩
    obtain ⟨k,w⟩ := ih (Nat.lt_of_lt_of_le l (lenOpen _)) (mt (movesOpen l c).mp short)
    rw [e] at k w
    exact ⟨k.trans m,fun x h => f x (w x h)⟩

/-- Opening the enclosing call leaves the choice *inside* its parameter
unchanged, provided the parameter is itself a function. -/
theorem preserved (o : Opens n a b j) (p : 0 < a.rightLen) (q : 0 < a.input.rightLen) :
    0 < b.input.rightLen ∧ (Moves b.input ↔ Moves a.input) := by
  induction o with
  | nil => exact ⟨q,Iff.rfl⟩
  | @step u t _ _ _ c _ _ ih =>
    have l : 0 < t.rightLen := p
    have r : 0 < t.input.rightLen := q
    have e := (inputOpened (u := u) (d := 0) t l).1
    obtain ⟨h,g⟩ := ih (Nat.lt_of_lt_of_le l (lenOpen _)) (by
      rw [e]; exact Nat.lt_of_lt_of_le r (lenOpen _))
    rw [e] at g
    exact ⟨h,g.trans (movesOpen r c)⟩

/-- A lambda holding a marked parameter presents a genuinely fresh leaf
in its body. The assertion holds for every choice of opening names. -/
theorem marker (g : Closes n Γ (.arr a b) t j) (c : Closed a) (z : Moves t) :
    ∃ x, Clean (.fresh x) Γ ∧ ends x a := by
  have aux : t.input.ok (.scope t.leading) ∧
      (∀ x, ends x t.input → ends x a) ∧
      (Moves t → ∃ x, Clean (.fresh x) Γ ∧ ends x a) := by
    clear z
    induction g with
    | nil =>
      refine ⟨c,fun _ h => h,?_⟩
      rintro ⟨_,i,_⟩
      exact (Nat.not_lt_zero _ i).elim
    | @step x s j f _ _ ih =>
      obtain ⟨q,w,y⟩ := ih
      change (s.close x 0).input.ok _ ∧ (∀ v, ends v (s.close x 0).input → _) ∧ _
      rw [inputClosed, Nat.zero_add,leading,leadingClose]
      refine ⟨scopeClose q,fun v h => w v (closeEnd h),?_⟩
      rintro ⟨i,h,r⟩
      change i < (s.close x 0).leading+1 at h
      change Hit i (s.close x 0).input at r
      rw [inputClosed,Nat.zero_add] at r
      rw [leadingClose] at h
      rcases closeRef r with m | ⟨_,e⟩
      · have ne : i ≠ s.leading := by
          rintro rfl
          exact noRef q (Nat.le_refl _) m
        exact y ⟨i,by omega,m⟩
      · exact ⟨x,f,w x e⟩
  exact aux.2.2 z

theorem hitClose (h : Hit i a) : Hit i (a.close x d) := by
  induction a generalizing d i with
  | atom => contradiction
  | ref => exact h
  | arr _ _ _ ih => exact ih h
  | all _ ih => exact ih (i := i+1) h

theorem movesClose (a : Ty) : Moves (a.close x d) ↔ Moves a := by
  unfold Moves
  rw [inputClosed,leadingClose]
  refine exists_congr fun i => and_congr_right fun h => ⟨fun z => ?_, hitClose⟩
  exact (closeRef z).resolve_right (fun q => (by omega : i ≠ d + a.leading) q.1)

theorem closedHead (g : Closes n Γ (.arr a b) t j) :
    t.rightLen = b.rightLen+1 ∧ t.input.rightLen = a.rightLen ∧
      (Moves t.input ↔ Moves a) := by
  induction g with
  | nil => exact ⟨rfl,rfl,Iff.rfl⟩
  | step _ _ _ ih =>
    simp only [rightLen,lenClose,input,inputClosed,movesClose]
    exact ih

/-- If the generic domain has no arrow but is callable, its own prefix
binds its result. Substitution from farther out cannot change its length. -/
theorem noRoom (h : a.rightLen = 0) (c : Closed a) (o : Opens n a (.arr v w) j) :
    internal 0 a := by
  rcases terminal c with z | ⟨x,z⟩
  · exact z
  exfalso
  have aux : ∀ {t b j}, Opens n t b j → ends x t → b.rightLen = t.rightLen := by
    intro t b k g
    induction g with
    | nil => exact fun _ => rfl
    | @step u b _ _ _ _ _ _ ih =>
      intro f
      have z := ends.opened (a := b) (u := u) (d := 0) f
      exact (ih z.1).trans z.2
  have k := aux o z
  rw [h,rightLen] at k
  exact Nat.succ_ne_zero _ k

theorem closedInside (g : Closes n Γ (.arr a b) t j) (h : internal 0 a) :
    internal 0 t.input ∧ t.input.rightLen = a.rightLen := by
  induction g with
  | nil => exact ⟨h,rfl⟩
  | step _ _ _ ih =>
    rw [input,inputClosed,lenClose]
    exact ⟨ih.1.close,ih.2⟩

theorem openedInside (g : Opens n t (.arr v w) j) (h : internal 0 t.input) (p : 0 < t.rightLen) :
    v.rightLen = t.input.rightLen := by
  generalize e : Ty.arr v w = u at g
  induction g with
  | nil => cases e; rfl
  | @step z a _ _ _ _ _ _ ih =>
    have l : 0 < a.rightLen := p
    have f := (inputOpened (u := z) (d := 0) a l).1
    obtain ⟨m,k⟩ := internal.opened (a := a.input) (u := z) h (Nat.zero_le (0+a.leading))
    rw [← f] at m k
    exact (ih m (Nat.lt_of_lt_of_le l (lenOpen _)) e).trans k

end FrontierResearch.Copies
