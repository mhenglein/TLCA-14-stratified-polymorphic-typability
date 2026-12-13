import FrontierResearch.Hidden

namespace FrontierResearch.Binding
open Term Silent Switch

/-- Extra observations on a single intermediate term. They must agree
on identical terms and be preserved when building a common context. -/
structure Compatible (R : Term → Term → Prop) : Prop where
  same : ∀ t, R t t
  lam : ∀ {a b}, R a b → R (.lam a) (.lam b)
  app : ∀ {a b c d}, R a b → R c d → R (.app a c) (.app b d)

/-- Match every strong beta step at the same address in both directions.
In addition to the step data and exact global normal forms of Bisim,
check R at every related pair, including the initial one. -/
def Observed (R : Term → Term → Prop) (a b : Term) : Prop :=
  ∃ J, J a b ∧ Bisim J ∧ ∀ ⦃s t⦄, J s t → R s t

def Tests (R : Term → Term → Prop) (a b : Term) : Prop :=
  ∀ c : Term, Observed R (c.subst (single a)) (c.subst (single b))

variable {R J : Term → Term → Prop}

theorem inContext (c : Compatible R) (p : ∀ ⦃a b⦄, J a b → R a b)
    (z : Surround J a b) : R a b := by
  induction z with
  | var => exact c.same _
  | lam _ r => exact c.lam r
  | app _ _ r s => exact c.app r s
  | hide h _ _ => exact c.app (c.same _) (p h)

/-- A witness which survives building more context, including under lambdas. -/
def Protected (R : Term → Term → Prop) (a b : Term) : Prop :=
  ∃ J, Surround J a b ∧ Bisim J ∧ ∀ ⦃s t⦄, J s t → R s t

theorem Protected.tests (c : Compatible R) (s : Protected R a b) : Tests R a b := by
  obtain ⟨J,h,p,q⟩ := s
  intro t
  refine ⟨Surround J,(Surround.refl t).replaced ?_,p.surround,fun _ _ => inContext c q⟩
  intro i
  cases i with
  | zero => exact h
  | succ _ => exact .var

theorem throughLambdas (c : Compatible R) (h : R u v) (k : Nat) :
    R (wrap k u) (wrap k v) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact c.lam ih

theorem stages (c : Compatible R) (h : R u v) (z : Paired k u v a b) : R a b := by
  rcases z with rfl | ⟨i,rfl,rfl⟩
  · exact c.same _
  apply c.lam
  apply c.app (c.same _)
  cases i with
  | before r =>
    exact c.app (c.lam (c.app (c.app (c.same _) (c.app (c.same _) h)) (c.same r))) (c.same _)
  | middle r => exact c.app (c.app (c.same _) (c.app (c.same _) h)) (c.same r)
  | after r => exact c.app (c.app (c.same _) (throughLambdas c h k)) (c.same r)

def program (k : Nat) (h u v : Term) := guardTerm (test k h u v)

theorem scopedTest (k : Nat) (ch : Scoped 0 h) (x : Scoped 0 u) (y : Scoped 0 v) :
    Scoped 0 (test k h u v) := by
  have one : Scoped 1 (first k) := by
    have ht := (firstScoped k).ren (ρ := id) (k := 1) (by simp)
    rwa [renId] at ht
  have ren : ∀ t, Scoped 0 t → Scoped 2 t.shift.shift :=
    fun _ z => (z.ren (k := 1) (ρ := Nat.succ) (by simp)).ren
      (fun _ e => Nat.succ_lt_succ e)
  exact ⟨Nat.zero_lt_succ _,
    ⟨⟨Nat.lt_succ_self _,Nat.zero_lt_succ _,ren _ x⟩,
      ren _ ch,Hidden.scopedTrail k ⟨Nat.zero_lt_succ _,ren _ y⟩⟩,one⟩

theorem closed (k : Nat) (ch : Scoped 0 h) (x : Scoped 0 u) (y : Scoped 0 v) :
    Scoped 0 (program k h u v) :=
  ⟨Nat.zero_lt_succ _,scopedTest k ch x y⟩

/-- No reduction in any context ever calls u with an argument. -/
theorem guardedPair (k : Nat) (c : Compatible R) (ch : Scoped 0 h)
    (x : Scoped 0 u) (y : Scoped 0 v) (fu : Final u) (fv : Final v)
    (sh : Silent.Shape u v) (r : R u v) :
    Protected R (program k h u v) (program k h v v) := by
  refine ⟨Paired k u v,.hide ?_ (scopedTest k ch x y) (scopedTest k ch y y),
    pairedBisim k x y fu fv sh,fun _ _ => stages c r⟩
  unfold test pair
  have fixed : ∀ {t : Term}, Scoped 0 t → t.shift.shift = t := by
    intro t z
    unfold shift
    rw [z.keepRen (by simp),z.keepRen (by simp)]
  rw [fixed x, fixed y]
  exact .inr ⟨.before (active k h v),rfl,rfl⟩

theorem unguard (pos : 2 ≤ n) :
    Typable n (program k h u v) ↔ Typable n (test k h u v) := by
  have i : Typable n ident := ⟨[],_,by simp [Clean],
    .lam (a := .atom 0) True.intro (.var rfl)⟩
  exact (erasing (t := ident) (by omega)).trans ⟨And.right,fun z => ⟨i,z⟩⟩

end FrontierResearch.Binding
