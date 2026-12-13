import FrontierResearch.Scope

namespace FrontierResearch.Ty

/-- Follow the leading binders to the first domain, retaining their scopes.
At a bare variable, keep the variable itself. -/
def face : Ty → Ty
  | .all b => .all b.face
  | .arr a _ => a
  | t => t

/-- No leading quantifier can change the first domain at order n. -/
def Locked (n : Nat) : Ty → Prop
  | .all b => Locked n b ∧ (b.level 0 ≤ n → b.face.level 0 = 0)
  | _ => True

def arrows : Ty → Nat
  | .all b => b.arrows
  | .arr a b => a.arrows + b.arrows + 1
  | _ => 0

def width : Ty → Nat
  | .all b => b.width
  | .arr a _ => a.arrows + 1
  | _ => 0

theorem width_le (a : Ty) : a.width ≤ a.arrows := by
  induction a with
  | all _ i => exact i
  | arr => simp only [width, arrows]; omega
  | atom | ref => exact Nat.le_refl _

theorem faceOk {a : Ty} (c : a.ok g) : a.face.ok g := by
  induction a generalizing g with
  | atom | ref => exact c
  | arr => exact c.1
  | all _ i => exact i (g := g.down) c

theorem innerClose (a : Ty) (lt : i < d) :
    (a.close x d).level i = a.level i := by
  induction a generalizing d i with
  | atom => simp only [close]; split <;> simp [level, Nat.ne_of_lt lt]
  | ref => rfl
  | arr _ _ p q => simp only [close, level, p lt, q lt]
  | all _ p => exact p (Nat.succ_lt_succ lt)

theorem innerOpen (a : Ty) (lt : i < d) (c : Closed u) :
    (openAt u d a).level i = a.level i := by
  induction a generalizing d i with
  | atom => rfl
  | ref j =>
    by_cases h : d = j
    · subst j
      simp [openAt, level, Nat.ne_of_lt lt, (unchanged (weaken c (Nat.zero_le i)) (u := u)).2]
    · simp [openAt, h]
  | arr _ _ p q => simp only [openAt, level, p lt, q lt]
  | all _ p => exact p (Nat.succ_lt_succ lt)

theorem faceClose (a : Ty) : (a.close x d).face = a.face.close x d := by
  induction a generalizing d with
  | all _ i => exact congrArg Ty.all i
  | atom => simp only [close, face]; split <;> rfl
  | arr | ref => rfl

theorem innerFaceOpen (a : Ty) (lt : i < d) (c : Closed u) :
    (openAt u d a).face.level i = a.face.level i := by
  induction a generalizing d i with
  | atom => rfl
  | ref j =>
    by_cases h : d = j
    · subst j
      have z := (unchanged (weaken (faceOk c) (Nat.zero_le i)) (u := u)).2
      simp [openAt, face, level, Nat.ne_of_lt lt, z]
    · simp [openAt, h]
  | arr a _ => exact innerOpen a lt c
  | all _ p => exact p (Nat.succ_lt_succ lt)

theorem lockedClose (a : Ty) : Locked n (a.close x d) ↔ Locked n a := by
  induction a generalizing d with
  | all b i =>
    simp only [close, Locked, i, faceClose, innerClose _ (Nat.zero_lt_succ _)]
  | atom => simp only [close]; split <;> exact Iff.rfl
  | arr | ref => exact Iff.rfl

theorem lockedOpenBack (a : Ty) (c : Closed u) :
    Locked n (openAt u d a) → Locked n a := by
  induction a generalizing d with
  | all b i =>
    simp only [openAt, Locked, innerOpen b (Nat.zero_lt_succ _) c,
      innerFaceOpen b (Nat.zero_lt_succ _) c]
    exact fun h => ⟨i h.1, h.2⟩
  | atom | ref | arr => exact fun _ => True.intro

theorem noHit (t : Ty) (j : Nat) (k : t.level j = 0) : openAt u j t = t := by
  induction t generalizing j with
  | atom => rfl
  | ref i => simp [level] at k; simp [openAt, k]
  | all _ i => exact congrArg Ty.all (i (j+1) k)
  | arr a b p q =>
    simp only [level, forkCost] at k
    split at k <;> try omega
    rw [openAt, p j (by omega), q j (by omega)]

/-- When an opening misses the face, it leaves the domain itself intact. -/
theorem miss (a : Ty) (z : a.face.level d = 0) (c : Closed u) (h : Locked n a) :
    (openAt u d a).face = a.face ∧ (openAt u d a).width = a.width ∧
    Locked n (openAt u d a) := by
  induction a generalizing d with
  | atom => exact ⟨rfl, rfl, True.intro⟩
  | ref i =>
    simp only [face, level] at z
    split at z
    · contradiction
    · rename_i ne; simp [openAt, ne, h]
  | arr a b =>
    simp only [openAt, face, width, noHit a d z, Locked, and_self]
  | all b i =>
    obtain ⟨s,w,p⟩ := i (d := d+1) z h.1
    refine ⟨congrArg Ty.all s, w, p, ?_⟩
    change (openAt u (d+1) b).level 0 ≤ n → (openAt u (d+1) b).face.level 0 = 0
    rw [innerOpen _ (Nat.zero_lt_succ d) c, s]
    exact h.2

theorem closeCount (a : Ty) :
    (a.close x d).arrows = a.arrows ∧ (a.close x d).width = a.width := by
  induction a generalizing d with
  | atom => simp only [close]; split <;> exact ⟨rfl,rfl⟩
  | ref => exact ⟨rfl,rfl⟩
  | arr _ _ i j => simp [close, width, arrows, i.1, j.1]
  | all _ i => exact i (d := d+1)

theorem openCount (a : Ty) : a.arrows ≤ (openAt u d a).arrows := by
  induction a generalizing d with
  | atom | ref => exact Nat.zero_le _
  | arr _ _ i j => exact Nat.succ_le_succ (Nat.add_le_add i j)
  | all _ i => exact i (d := d+1)

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

/-- A variable with a locked assumption keeps its first-domain width.
Its result can grow, but it cannot lose arrows or gain free names on the face. -/
theorem lockedUse (h : Deriv n Γ (.var i) b) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (p : Locked n a) :
    Locked n b ∧ b.width = a.width ∧ a.arrows ≤ b.arrows ∧
    ∀ y, a.ok (.fresh y) → b.face.ok (.fresh y) := by
  generalize eq : Term.var i = t at h
  induction h with
  | var v =>
    cases eq
    rw [e] at v
    cases v
    exact ⟨p,rfl,Nat.le_refl _,fun _ f => faceOk f⟩
  | lam | app => cases eq
  | @gen x Γ t b fresh sub ih =>
    obtain ⟨l,w,m,f⟩ := ih c e eq
    have z := f x (fresh a (List.mem_of_getElem? e))
    have j := faceOk (sub.closed c)
    have unchangedFace : (b.close x 0).face = b.face := by rw [faceClose, noClose z]
    refine ⟨⟨(lockedClose b).mpr l, fun _ => ?_⟩, ?_, ?_, ?_⟩
    · rw [unchangedFace]; exact (unchanged j (u := b)).2
    · exact (closeCount b).2.trans w
    · exact Nat.le_trans m (Nat.le_of_eq (closeCount b).1.symm)
    · intro y v
      change (b.close x 0).face.ok (.fresh y)
      rw [unchangedFace]
      exact f y v
  | @inst Γ t b u sub cost cl ih =>
    obtain ⟨l,w,m,f⟩ := ih c e eq
    obtain ⟨s,j,k⟩ := miss b (l.2 cost) cl l.1
    refine ⟨k,j.trans w,Nat.le_trans m (openCount b), fun y g => ?_⟩
    rw [s]
    exact f y g

theorem appParts (h : Deriv n Γ (.app f t) c) :
    ∃ a b, Deriv n Γ f (.arr a b) ∧ Deriv n Γ t a := by
  generalize eq : Term.app f t = v at h
  induction h with
  | var | lam => cases eq
  | app p q => cases eq; exact ⟨_,_,p,q⟩
  | inst _ _ _ ih | gen _ _ ih => exact ih eq

theorem selfNeedsChange (h : Deriv n Γ (.app (.var i) (.var i)) b)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a) : ¬ Locked n a := by
  intro l
  obtain ⟨u,v,f,t⟩ := appParts h
  have w := (lockedUse f c e l).2.1
  have q := (lockedUse t c e l).2.2.1
  have j := width_le a
  change u.arrows + 1 = a.width at w
  omega

end FrontierResearch
