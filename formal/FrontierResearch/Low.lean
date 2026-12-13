import FrontierResearch.Criterion
namespace FrontierResearch

inductive Shape where
  | leaf
  | fork (a b : Shape)

def erase : Ty → Shape
  | .atom _ | .ref _ => .leaf
  | .arr a b => .fork (erase a) (erase b)
  | .all b => erase b

/-- At zero this is ordinary Curry typing over a single base sort.
    At one a leaf can be expanded to any tree. -/
inductive Simple (n : Nat) : List Shape → Term → Shape → Prop where
  | var : Γ[i]? = some a → Simple n Γ (.var i) a
  | lam : Simple n (a :: Γ) t b → Simple n Γ (.lam t) (.fork a b)
  | app : Simple n Γ f (.fork a b) → Simple n Γ t a → Simple n Γ (.app f t) b
  | grow : n = 1 → Simple n Γ t .leaf → Simple n Γ t a

theorem eraseClose (a : Ty) : erase (a.close x d) = erase a := by
  induction a generalizing d with
  | atom => simp only [Ty.close]; split <;> rfl
  | ref => rfl
  | arr _ _ i j => simp [Ty.close, erase, i, j]
  | all _ i => simp [Ty.close, erase, i]

theorem eraseOpen (a u : Ty) (h : a.level d ≤ n) (le : n ≤ 1) :
    erase (Ty.openAt u d a) = erase a ∨ (n = 1 ∧ erase a = .leaf) := by
  induction a generalizing d with
  | atom => exact .inl rfl
  | ref i =>
    by_cases e : d = i
    · simp [Ty.level, e] at h
      exact .inr ⟨by omega, rfl⟩
    · simp [Ty.openAt, e]
  | arr a b i j =>
    simp [Ty.level, forkCost] at h
    have zero : max (a.level d) (b.level d) = 0 := by split at h <;> omega
    have aux (t : Ty) (z : t.level d = 0) : Ty.openAt u d t = t := by
      clear i j h zero
      induction t generalizing d with
      | atom => rfl
      | ref => simp [Ty.level] at z; simp [Ty.openAt, z]
      | all _ ih => exact congrArg Ty.all (ih z)
      | arr a b l r =>
        simp [Ty.level, forkCost] at z
        simp [Ty.openAt, l (d := d) (by omega), r (d := d) (by omega)]
    left
    simp [Ty.openAt, aux a (by omega), aux b (by omega)]
  | all _ i => exact i h

theorem toSimple (h : Deriv n Γ t a) (le : n ≤ 1) :
    Simple n (Γ.map erase) t (erase a) := by
  induction h with
  | var e => exact .var (by simp [e])
  | lam _ _ i => exact .lam i
  | app _ _ i j => exact .app i j
  | gen _ _ i => rw [erase, eraseClose]; exact i
  | @inst _ _ b u _ k _ i =>
    rcases eraseOpen b u k le with e | ⟨e,r⟩
    · rw [e]; exact i
    · exact .grow e (by rw [← r]; exact i)

def bottom : Ty := .all (.ref 0)

def liftShape (n : Nat) : Shape → Ty
  | .leaf => if n = 1 then bottom else .atom 0
  | .fork a b => .arr (liftShape n a) (liftShape n b)

theorem liftClosed (a : Shape) : Closed (liftShape n a) := by
  induction a with
  | leaf =>
    simp only [liftShape]
    split
    · exact Nat.zero_lt_one
    · trivial
  | fork _ _ i j => exact ⟨i,j⟩

theorem fromSimple (h : Simple n Γ t a) :
    Deriv n (Γ.map (liftShape n)) t (liftShape n a) := by
  induction h with
  | var e => exact .var (by simp [e])
  | lam _ i => exact .lam (liftClosed _) i
  | app _ _ i j => exact .app i j
  | @grow Γ t b e _ i =>
    subst n
    exact .inst (b := .ref 0) i (by decide) (liftClosed b)

theorem lowOrders (le : n ≤ 1) : Typable n t ↔ ∃ Γ a, Simple n Γ t a := by
  constructor
  · rintro ⟨Γ,a,_,p⟩
    exact ⟨_,_,toSimple p le⟩
  · rintro ⟨Γ,a,p⟩
    refine ⟨_,_,?_,fromSimple p⟩
    intro b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
    exact liftClosed u

def ident : Term := .lam (.var 0)
def dup : Term := .lam (.app (.var 0) (.var 0))

theorem redex (n : Nat) : Typable n (.app ident ident) := by
  let a := Ty.arr (.atom 0) (.atom 0)
  exact ⟨[],a,by simp [Clean], .app (.lam (a := a) (by exact ⟨True.intro,True.intro⟩) (.var rfl))
    (.lam (by trivial) (.var rfl))⟩

theorem orderTwo : Typable 2 (.app dup ident) := by
  let a := Ty.all (.arr (.ref 0) (.ref 0))
  have i : Deriv 2 [] ident a :=
    .gen (Γ := []) (t := ident) (a := .arr (.atom 0) (.atom 0)) (x := 0) (by simp [Clean]) (.lam (a := .atom 0) (by trivial) (.var rfl))
  have f : Deriv 2 [a] (.var 0) (.arr a a) :=
    .inst (b := .arr (.ref 0) (.ref 0)) (u := a) (.var rfl) (by decide) (by exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩)
  exact ⟨[],a,by simp [Clean], .app (.lam (a := a) (by exact ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) (.app f (.var rfl))) i⟩

theorem lamInv (h : Simple n Γ (.lam t) c) :
    ∃ a b, c = .fork a b ∧ Simple n (a :: Γ) t b := by
  generalize e : Term.lam t = s at h
  induction h with
  | var | app => cases e
  | lam h => cases e; exact ⟨_,_,rfl,h⟩
  | grow _ _ i => obtain ⟨_,_,h,_⟩ := i e; cases h

theorem appInv (h : Simple n Γ (.app s t) c) :
    ∃ a b, Simple n Γ s (.fork a b) ∧ Simple n Γ t a := by
  generalize e : Term.app s t = u at h
  induction h with
  | var | lam => cases e
  | app f x => cases e; exact ⟨_,_,f,x⟩
  | grow _ _ i => exact i e

theorem rigid (h : Simple n (Shape.fork a b :: Γ) (.var 0) c) :
    c = .fork a b := by
  generalize e : Shape.fork a b :: Γ = Δ at h
  generalize r : Term.var 0 = t at h
  induction h with
  | var eq => cases r; cases e; simpa using eq.symm
  | lam | app => cases r
  | grow _ _ i => cases i e r

theorem belowTwo (le : n ≤ 1) : ¬ Typable n (.app dup ident) := by
  intro h
  obtain ⟨Γ,_,p⟩ := (lowOrders le).mp h
  obtain ⟨a,_,f,x⟩ := appInv p
  obtain ⟨l,r,rfl,_⟩ := lamInv x
  obtain ⟨_,_,e,d⟩ := lamInv f
  cases e
  obtain ⟨u,v,g,y⟩ := appInv d
  have q := rigid g
  have z := rigid y
  rw [z] at q
  have k := congrArg sizeOf q
  simp at k
  omega

theorem strictTwo : Accepts 2 (.app dup ident) ∧ ¬ Accepts 1 (.app dup ident) :=
  ⟨(characterize _ _).mp orderTwo, fun h => belowTwo (Nat.le_refl 1) (reconstruct h)⟩

end FrontierResearch

namespace FrontierResearch

/- The usual mutually recursive neutral and beta-normal grammars.
    The index is the available number of variable slots. -/
mutual
  inductive Neutral : Nat → Term → Prop where
    | var : i < k → Neutral k (.var i)
    | app : Neutral k s → Normal k t → Neutral k (.app s t)
  inductive Normal : Nat → Term → Prop where
    | head : Neutral k t → Normal k t
    | lam : Normal (k+1) t → Normal k (.lam t)
end

abbrev leaves (k : Nat) : List Shape := List.replicate k .leaf

theorem normalShape (h : Normal k t) : ∃ a, Simple 1 (leaves k) t a := by
  apply Normal.rec
    (motive_1 := fun k t _ => ∀ a, Simple 1 (leaves k) t a)
    (motive_2 := fun k t _ => ∃ a, Simple 1 (leaves k) t a) _ _ _ _ h
  · intro k i lt a
    exact .grow rfl (.var (by simp [leaves, lt]))
  · intro k s t _ _ p q a
    obtain ⟨b,r⟩ := q
    exact .app (p (.fork b a)) r
  · intro k t _ p
    exact ⟨_,p .leaf⟩
  · intro k t _ p
    obtain ⟨a,q⟩ := p
    rw [leaves, List.replicate_succ] at q
    exact ⟨_,.lam q⟩

theorem normalOne (h : Normal k t) : Typable 1 t :=
  (lowOrders (Nat.le_refl 1)).mpr ⟨leaves k, normalShape h⟩

theorem noSimpleDup : ¬ Typable 0 dup := by
  intro h
  obtain ⟨_,_,d⟩ := (lowOrders (by decide : 0 ≤ 1)).mp h
  obtain ⟨_,_,_,b⟩ := lamInv d
  obtain ⟨_,_,f,x⟩ := appInv b
  cases f with
  | grow e => cases e
  | var e =>
    cases x with
    | grow e => cases e
    | var g =>
      simp at e g
      have q := congrArg sizeOf (e.symm.trans g)
      simp at q
      omega

theorem strictOne : Typable 1 dup ∧ ¬ Typable 0 dup :=
  ⟨normalOne (k := 0) (.lam (.head (.app (.var (by decide)) (.head (.var (by decide)))))),
    noSimpleDup⟩

theorem levelChecks :
    (Ty.arr (.atom 0) (.atom 1)).level 0 = 0 ∧
    (Ty.all (.ref 0)).level 0 = 0 ∧
    (Ty.all (.ref 1)).level 0 = 1 ∧
    (Ty.arr (.ref 0) (.ref 0)).level 0 = 2 ∧
    (Ty.arr (.atom 0) (.arr (.ref 0) (.atom 0))).level 0 = 3 := by decide
end FrontierResearch
