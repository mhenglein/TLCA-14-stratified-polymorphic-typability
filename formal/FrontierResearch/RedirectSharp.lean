import FrontierResearch.RedirectStep
import FrontierResearch.HiddenExact

namespace FrontierResearch.Redirect
open Ty Term Switch Relay Hide

/-- Return the leftmost input after k further arguments. -/
theorem arityFirst (k : Nat) : arity (first k) = k+1 := by
  suffices ∀ i, arity (delay i k) = k by rw [first,arity,this]
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; rw [delay,arity,ih]

theorem withTrail (h : Call i j t) (k : Nat) : Call i (j+k) (trail k t) := by
  induction k generalizing j t with
  | zero => exact h
  | succ k ih => rw [trail]; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (.more h)

def add (u : Term) (t : Term) : Nat → Term
  | 0 => t
  | k+1 => .app (add u t k) u

theorem fed (k : Nat) (i y : Nat) (v : Term) (σ : Nat → Term) :
    (feed i y v k).subst σ = add (σ y) (.app (σ i) (v.subst σ)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [feed,subst,ih,add]; rfl

theorem addRun (h : Run t r) (u : Term) (k : Nat) : Run (add u t k) (add u r k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.fn

theorem addMore (u t : Term) (k : Nat) : add u t (k+1) = add u (.app t u) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [add,ih,add]

theorem arrive (k : Nat) (v u : Term) : Run (add u (.app (first k) v) k) v := by
  apply (addRun (Run.one (Beta.root (b := delay 0 k) (u := v))) u k).trans
  suffices ∀ i σ, Run (add u ((delay i k).subst σ) k) (σ i) from this 0 (single v)
  induction k with
  | zero => exact fun _ _ => .refl _
  | succ k ih =>
    intro i σ
    rw [Column.delayEq,addMore]
    have b := Beta.root (b := ((delay i k).subst σ).shift) (u := u)
    rw [eraseArgument] at b
    exact (addRun (.one b) u k).trans (ih _ _)

/-- A control with k+1 leading lambdas and k+2 arguments in the target.
The last I is part of that target. -/
def frame (r : Term) : Term :=
  .app (.app (.var 1) (.app (.var 0) dup.discard)) (.app dup r)

def old (k : Nat) := Term.app (.lam (frame (.app (trail k (.app (.var 0) ident)) ident))) (first k)

def newBody (k : Nat) : Term :=
  .app (.app (.var 2) (.app (.var 0) dup.discard)) (.app dup (feed 0 1 dup.discard (k+1)))

theorem before (le : k+2 ≤ n) : Typable n (old k) := by
  let h := Term.lam (.app dup (.app (.var 0) ident))
  have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have c : Closed (.arr polyId polyId) := ⟨cp,cp⟩
  have dp : Deriv n [] dup (.arr polyId polyId) :=
    .lam cp (.app (.inst (b := .arr (.ref 0) (.ref 0)) (u := polyId)
      (.var rfl) (by change 2 ≤ n; omega) cp) (.var rfl))
  have ok : Typable n (.app h ident) :=
    ⟨[],_,by simp [Clean],
      .app (.lam c (.app (weakenClosed dp) (.app (.var rfl) (weakenClosed (identityType n)))))
        (.lam cp (.var rfl))⟩
  have a : Typable n dup.discard :=
    (abstractBody (by omega)).mpr (monotone (by omega) strictOne.1)
  have p := (withoutWrapper (by omega)).mp ((independent le).mpr ⟨a,ok⟩)
  have r := p.step (.fn (.body (.arg .root)))
  exact r

theorem after (n k : Nat) : ¬ Typable n (.app (.lam (newBody k)) (first k)) := by
  intro w
  have a := (w.step .root).argument
  change Typable n (.app dup ((feed 0 1 dup.discard (k+1)).subst (single (first k)))) at a
  rw [fed,add] at a
  obtain ⟨_,r⟩ := ((arrive k dup.discard (.var 0)).fn (v := .var 0)).arg (v := dup)
  exact noLoop n ((a.steps r).step (.arg .root))

/-- Falsification test for loosening only the arity guard. -/
theorem shortByOne (k : Nat) :
    ∃ t u v s, (old k).shift = .app (.lam t) s ∧ arity s = k+1 ∧
      Take 1 0 id t v ∧ Put (k+1) 0 1 v t u ∧
      Typable (k+2) (old k) ∧ ¬ Typable (k+2) (.app (.lam u) s) := by
  unfold old frame shift
  simp only [ren,firstRen,trailRen]
  refine ⟨_,newBody k,dup.discard,first k,rfl,arityFirst k,?_,?_,before (Nat.le_refl _),after _ _⟩
  · exact .fn (.arg .here)
  · have s : Call 0 k (trail k (.app (.var 0) ident)) := by
      simpa using withTrail (Call.one (i := 0) (v := ident)) k
    exact .arg (.arg (.here (.more s)))

/-- At the valid threshold take only the prefix with k+1 inputs.
Its pending identity is retained. The result still exposes D D. -/
def partialBody (k : Nat) : Term :=
  .app (.app (.var 2) (.app (.var 0) dup.discard))
    (.app dup (.app (feed 0 1 dup.discard k) ident))

theorem detect (le : n ≤ k+1) : Step n (old k) (.app (.lam (partialBody k)) (first k)) := by
  unfold Step old frame shift
  simp only [ren,firstRen,trailRen]
  have s : Call 0 k (trail k (.app (.var 0) ident)) := by
    simpa using withTrail (Call.one (i := 0) (v := ident)) k
  exact .root le (Nat.le_of_eq (arityFirst k).symm) (.fn (.arg .here)) (.arg (.arg (.fn (.here s))))

theorem exact (pos : 1 ≤ n) (k : Nat) : Typable n (old k) ↔ k+2 ≤ n := by
  refine ⟨fun d => ?_,before⟩
  apply Classical.byContradiction
  intro h
  have a := ((redirect (detect (by omega)) pos d).step .root).argument
  change Typable n (.app dup (.app ((feed 0 1 dup.discard k).subst (single (first k))) ident)) at a
  rw [fed] at a
  obtain ⟨_,r⟩ := ((arrive k dup.discard (.var 0)).fn (v := ident)).arg (v := dup)
  exact noLoop n ((a.steps r).step (.arg .root))

/-- Two paths below different lambdas. The source refers to its own
binder. The copied input must instead refer to the new free variable. -/
def nested (i : Nat) (v : Term) : Term :=
  .lam (.app (.app (.var 1) v) (.var i))

theorem capture :
    Take 1 0 id (.app (nested 0 (.var 0)) (nested 0 ident)) (.var 1) ∧
    Put 1 0 1 (.var 1) (.app (nested 0 (.var 0)) (nested 0 ident))
      (.app (nested 0 (.var 0)) (nested 2 (.var 2))) ∧
    Step 2 (.app (.lam (.app (.app (.var 0) ident) ident)) (.lam (.lam (.var 0))))
      (.app (.lam (.app (.app (.var 0) ident) (.var 1))) (.lam (.lam (.var 0)))) := by
  exact ⟨.fn (.body (.fn .here)), .arg (.body (.here (.more .one))),
    .root (k := 1) (by decide) (by decide) (.fn .here) (.here (.more .one))⟩

end FrontierResearch.Redirect
