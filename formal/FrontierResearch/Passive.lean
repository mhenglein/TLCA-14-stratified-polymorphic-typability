import FrontierResearch.Traces

namespace FrontierResearch
open Ty Term

/-- Count lambdas up to the first variable or application. -/
def arity : Term → Nat
  | .lam t => arity t + 1
  | _ => 0

theorem arityRen (t : Term) (ρ : Nat → Nat) : arity (t.ren ρ) = arity t := by
  induction t generalizing ρ <;> simp_all [ren,arity]

theorem noHeadLambda (h : Final (.app f u)) : arity f = 0 := by
  cases f with
  | lam _ => exact (h .root).elim
  | _ => rfl

/-- A fresh atom for the substituted slot. Every other slot has the
universal leaf. The observed substitution is arbitrary on other slots
as long as it does not expose a lambda there. -/
structure Trial (Γ : List Ty) (σ : Nat → Term) (i : Nat) : Prop where
  target : Γ[i]? = some (.atom 0)
  other : ∀ j, j < Γ.length → j ≠ i → Γ[j]? = some bottom ∧ arity (σ j) = 0
  exposed : 0 < arity (σ i)

theorem Trial.lift (h : Trial Γ σ i) : Trial (bottom :: Γ) (liftTerms σ) (i+1) := by
  refine ⟨h.target,?_,by simpa [liftTerms,shift,arityRen] using h.exposed⟩
  intro j le ne
  cases j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j =>
    obtain ⟨e,v⟩ := h.other j (by simpa using le) (by omega)
    exact ⟨e,by simpa [liftTerms,shift,arityRen] using v⟩

/-- The third field distinguishes a returned copy from all uses
inside arguments. Those uses cannot change the outer arity. -/
structure Reading (Γ : List Ty) (σ : Nat → Term) (i : Nat) (t : Term) : Prop where
  accepts : ∃ a, Closed a ∧ Deriv 2 Γ t a
  neutral : arity (t.subst σ) = 0 → ∀ a, Closed a → Deriv 2 Γ t a
  result :
    (t = delay i (arity t) ∧ arity (t.subst σ) = arity t + arity (σ i)) ∨
    (arity (t.subst σ) = arity t ∧ ∃ b, Closed b ∧ b.ok (.fresh 0) ∧ Deriv 2 Γ t b)

theorem readNormal (h : Trial Γ σ i) (len : sizeOf t ≤ Γ.length)
    (z : Final (t.subst σ)) : Reading Γ σ i t := by
  induction t generalizing Γ σ i with
  | var j =>
    by_cases eq : j = i
    · subst j
      exact ⟨⟨.atom 0,True.intro,.var h.target⟩,
        fun e => (Nat.ne_of_gt h.exposed e).elim,.inl ⟨rfl, by simp [arity,subst]⟩⟩
    obtain ⟨e,v⟩ := h.other j (by simp at len; omega) eq
    have d : Deriv 2 Γ (.var j) bottom := .var e
    exact ⟨⟨bottom,Nat.zero_lt_one,d⟩,fun _ _ => fromLeaf d (by decide),
      .inr ⟨v,bottom,Nat.zero_lt_one,True.intro,d⟩⟩
  | lam t p =>
    rw [subst] at z
    have r := p h.lift (by simp at len ⊢; omega) (fun _ _ s => z (.body s))
    obtain ⟨a,cl,d⟩ := r.accepts
    refine ⟨⟨.arr bottom a,⟨Nat.zero_lt_one,cl⟩,.lam Nat.zero_lt_one d⟩,
      by simp [subst,arity],?_⟩
    rcases r.result with ⟨e,v⟩ | ⟨e,b,c,f,l⟩
    · left
      simp only [liftTerms,shift,arityRen] at v
      exact ⟨by rw [arity,delay,← e],by rw [subst,arity,arity,v]; omega⟩
    · exact .inr ⟨by rw [subst,arity,arity,e], .arr bottom b,
        ⟨Nat.zero_lt_one,c⟩,⟨True.intro,f⟩,.lam Nat.zero_lt_one l⟩
  | app f u l r =>
    rw [subst] at z
    simp at len
    have fn := l h (by omega) (fun _ _ s => z (.fn s))
    have arg := r h (by omega) (fun _ _ s => z (.arg s))
    obtain ⟨a,c,d⟩ := arg.accepts
    have any : ∀ b, Closed b → Deriv 2 Γ (.app f u) b := fun b cl =>
      .app (fn.neutral (noHeadLambda z) (.arr a b) ⟨c,cl⟩) d
    have q := any bottom Nat.zero_lt_one
    exact ⟨⟨bottom,Nat.zero_lt_one,q⟩,fun _ => any,.inr ⟨rfl,bottom,Nat.zero_lt_one,True.intro,q⟩⟩

theorem consume (d : Deriv 2 (.atom 0 :: leavesEnv k) t b) (c : Closed b)
    (f : b.ok (.fresh 0)) : Typable 2 (.app dup (.lam t)) := by
  have g : Clean (.fresh 0) (leavesEnv k) := by
    intro a h
    obtain rfl : a = bottom := (List.mem_replicate.mp h).2
    trivial
  have p := Deriv.gen g (Deriv.lam (a := .atom 0) True.intro d)
  rw [close, noClose f] at p
  have u : Deriv 2 (leavesEnv k) (.lam t) (waitFor 1 b) := by
    simpa only [close,if_true,waitFor] using p
  have w := waitClosed 1 c
  have v : Deriv 2 (waitFor 1 b :: leavesEnv k) (.var 0) (waitFor 1 b) := .var rfl
  exact ⟨_,_,leavesClean _,.app (.lam w (.app (skipCall (r := 0) v (by decide) c w) v)) u⟩

/-- Read just the initial and final numbers of leading lambdas. -/
def twoCost (a z : Term) := if arity z < arity a then 2 else arity a + 1

/-- After D A → A A, one more root step is assumed to reach a normal
form. No other hypothesis on A, including closedness or normality. -/
theorem twoStepOrder (step : Beta (.app a a) [] z) (stop : Final z) (n : Nat) :
    Typable n (.app dup a) ↔ twoCost a z ≤ n := by
  cases step with
  | @root t =>
    let k := sizeOf t
    have trial : Trial (.atom 0 :: leavesEnv k) (single (.lam t)) 0 := by
      refine ⟨rfl,?_,Nat.zero_lt_succ _⟩
      intro j lt ne
      cases j with
      | zero => contradiction
      | succ j =>
        simp [leavesEnv] at lt
        exact ⟨by simp [leavesEnv,lt],rfl⟩
    have obs := readNormal trial (by simp [leavesEnv,k]) stop
    unfold twoCost
    rcases obs.result with ⟨e,h⟩ | ⟨h,b,c,f,d⟩
    · simp only [single,arity] at h
      rw [arity, h, if_neg (by omega)]
      have eq : Term.lam t = first (arity t) := congrArg Term.lam e
      exact (congrArg (fun v => Typable n (.app dup v)) eq).to_iff.trans
        (projectionOrder (arity t) n)
    · rw [arity, h, if_pos (Nat.lt_succ_self _)]
      exact ⟨dupLamLower,fun le => monotone le (consume d c f)⟩

/-- The second step leaves two copies in arguments under a binder.
The free head (index one under that binder) can absorb both. -/
def passTwice : Term :=
  .lam (.lam (.app (.app (.var 2) (.var 1)) (.var 1)))

theorem passTwiceControl (n : Nat) : Typable n (.app dup passTwice) ↔ 2 ≤ n := by
  have head (i : Nat) {a b : Term} (l : Final a) (r : Final b) :
      Final (.app (.app (.var i) a) b) := by
    intro p v s
    cases s with
    | arg t => exact r t
    | fn t =>
      cases t with
      | fn u => exact Final.var u
      | arg u => exact l u
  have h : Final passTwice.shift := (head _ Final.var Final.var).lam.lam
  have step : Beta (.app passTwice passTwice) []
      (.lam (.app (.app (.var 1) passTwice.shift) passTwice.shift)) := .root
  exact twoStepOrder step (head _ h h).lam n

/-- The second root step of D D loops and fails the endpoint test. -/
theorem loopControl : Beta (.app dup dup) [] (.app dup dup) ∧ ¬ Final (.app dup dup) :=
  ⟨.root,fun f => f .root⟩

end FrontierResearch
