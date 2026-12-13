import FrontierResearch.Contextual
import FrontierResearch.Switch

namespace FrontierResearch.Hidden
open Term Silent Switch

def last (k : Nat) := wrap k ident

def program (k : Nat) (u : Term) :=
  guardTerm (test k dup u (last k))

theorem lastFixed (k : Nat) (ρ : Nat → Nat) : (wrap k ident).ren ρ = wrap k ident :=
  wrapRen _ (fun _ => rfl) _ _

theorem scopedTrail (k : Nat) (p : Scoped d t) : Scoped d (trail k t) := by
  induction k generalizing t with
  | zero => exact p
  | succ _ ih => exact ih ⟨p,Nat.zero_lt_succ _⟩

theorem scopedTest (k : Nat) (c : Scoped 0 u) :
    Scoped 0 (test k dup u (last k)) := by
  have v := wrappedIdentScoped k
  have one : Scoped 1 (first k) := by
    have ht := (firstScoped k).ren (ρ := id) (k := 1) (by simp)
    rwa [renId] at ht
  have ren : ∀ t, Scoped 0 t → Scoped 2 t.shift.shift :=
    fun _ z => (z.ren (k := 1) (ρ := Nat.succ) (by simp)).ren
      (fun _ e => Nat.succ_lt_succ e)
  exact ⟨Nat.zero_lt_succ _,
    ⟨⟨Nat.lt_succ_self _,Nat.zero_lt_succ _,ren _ c⟩,
      ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,scopedTrail k ⟨Nat.zero_lt_succ _,ren _ v⟩⟩,one⟩

theorem scopedProgram (k : Nat) (c : Scoped 0 u) : Scoped 0 (program k u) :=
  ⟨Nat.zero_lt_succ _,scopedTest k c⟩

theorem lastDup (k n : Nat) : Typable n (.app dup (last k)) ↔ 2 ≤ n := by
  cases k with
  | zero => exact projectionOrder 0 n
  | succ k => exact laterSelector k 0 n

theorem inspect (d : Typable n (program k u)) : 2 ≤ n := by
  have y := d.argument
  have z := monotone (Nat.le_max_right 1 n) y
  have pos := Nat.le_max_left 1 n
  have q := extract pos ((withoutWrapper pos).mp z)
  have := (lastDup _ _).mp q
  omega

theorem unguard (pos : 2 ≤ n) :
    Typable n (program k u) ↔ Typable n (test k dup u (last k)) := by
  have i : Typable n ident := ⟨[],_,by simp [Clean],
    .lam (a := .atom 0) True.intro (.var rfl)⟩
  exact (erasing (t := ident) (by omega)).trans ⟨And.right,fun z => ⟨i,z⟩⟩

theorem hard (k n : Nat) : Typable n (program k (first k)) ↔ k+2 ≤ n := by
  constructor
  · intro d
    exact ((threshold k _ (inspect d)).mp d.argument).1
  · intro hi
    have l : 2 ≤ n := by omega
    exact (unguard l).mpr ((threshold k _ l).mpr ⟨hi,(lastDup _ _).mpr l⟩)

theorem easy (k n : Nat) : Typable n (program k (last k)) ↔ 2 ≤ n := by
  refine ⟨inspect,fun pos => ?_⟩
  exact (unguard pos).mpr ((twin k pos).mpr ((lastDup _ _).mpr pos))

theorem allContexts (k : Nat) :
    Tested (program k (first k)) (program k (last k)) := by
  apply Same.guarded _ (scopedTest _ (firstScoped k)) (scopedTest _ (wrappedIdentScoped k))
  unfold test pair
  simp only [shift,firstRen,last,lastFixed]
  exact silentPair k _

/-- A closed pair, including an exact test of both least orders. -/
theorem separation (k : Nat) :
    ∃ a b, Scoped 0 a ∧ Scoped 0 b ∧ Tested a b ∧
      ∀ n, (Typable n a ↔ k+2 ≤ n) ∧ (Typable n b ↔ 2 ≤ n) :=
  ⟨_,_,scopedProgram _ (firstScoped k),scopedProgram _ (wrappedIdentScoped k),
    allContexts k,fun n => ⟨hard k n,easy k n⟩⟩

/-- Even restricted to closed inputs, no decision invariant under the
stated observation in all untyped testing contexts can be exact. -/
theorem noInvariant (pos : 2 ≤ n) :
    ¬ ∃ P : Term → Prop, (∀ t, Scoped 0 t → (P t ↔ Typable n t)) ∧
      ∀ a b, Scoped 0 a → Scoped 0 b → Tested a b → (P a ↔ P b) := by
  rintro ⟨P,h,w⟩
  obtain ⟨a,b,x,y,q,g⟩ := separation n
  have d := (h a x).mp ((w a b x y q).mpr ((h b y).mpr ((g n).2.mpr pos)))
  have := (g n).1.mp d
  omega

/-- Testing an isolated projection is strictly stronger than observing
this projection buried in the two programs. -/
theorem isolated (k : Nat) : ¬ Tested (first (k+1)) (last (k+1)) := by
  intro o
  obtain ⟨_,h,z⟩ := o (.var 0)
  have eq : first (k+1) = wrap (k+1) ident :=
    (z h).2.2.1 (firstFinal _)
  have diff : ∀ i j, delay i (j+1) ≠ wrap j ident := by
    intro i j
    induction j generalizing i with
    | zero => simp [delay,wrap,ident]
    | succ j ih =>
      intro e
      exact ih (i+1) (Term.lam.inj e)
  exact diff 0 k (Term.lam.inj eq)

end FrontierResearch.Hidden
