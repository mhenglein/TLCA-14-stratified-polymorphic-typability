import FrontierResearch.PrefixControls
import FrontierResearch.PaddingRun
import FrontierResearch.BindingReceiver

namespace FrontierResearch.Prefix
open Term Switch Relay Only Distribute Redirect

/-- Extend the sharp one-argument example by j ignored parameters. -/
def testBody (k : Nat) (p : Term) : Term :=
  .app (.app (.var 1) (.app p dup.discard))
    (.app dup (.app (trail k (.app p ident)) ident))

def start (j k : Nat) :=
  Term.app (.lam (testBody k (trail j (.var 0)))) (wrap j (first k))

theorem repeated (e : Spread u v) (k : Nat) : Spread (trail k u) (trail k v) := by
  induction k generalizing u v with
  | zero => exact e
  | succ k ih => exact ih (.app e (Padding.intact Nat.zero_lt_one))

theorem expand (e : Spread u v) (k : Nat) : Spread (testBody k u) (testBody k v) := by
  have i : Spread ident ident := Padding.intact Nat.zero_lt_one
  have d : Spread dup dup := Padding.intact ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have s : Spread dup.discard dup.discard :=
    Padding.intact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  exact .app (.app (.var (by decide)) (.app e s))
    (.app d (.app (repeated (.app e i) k) i))

theorem sameTrail (e : SameAt n u v) (k : Nat) : SameAt n (trail k u) (trail k v) := by
  induction k generalizing u v with
  | zero => exact e
  | succ k ih => exact ih (e.app (.refl _))

theorem sameTest (e : SameAt n u v) (k : Nat) : SameAt n (testBody k u) (testBody k v) :=
  ((SameAt.refl _).app (e.app (.refl _))).app
    ((SameAt.refl _).app ((sameTrail (e.app (.refl _)) k).app (.refl _)))

theorem success (j k : Nat) : Typable (k+2) (start j k) := by
  induction j with
  | zero => exact before (Nat.le_refl _)
  | succ j ih =>
    have z : Spread (.app (.var 0) ident) (.app (delayed 0) ident) :=
      .call (Padding.intact Nat.zero_lt_one)
    have p := distribute (n := k+2) (by omega) (expand (repeated z j) k) (wrap j (first k))
    have e := sameTest (sameTrail (Padding.remove (k+2) (.var 0)) j) k
    have q := p.trans (e.lam.app (.refl _))
    have hh := (q .hole).mpr ih
    unfold start
    rw [wrap,trail]
    change Typable (k+2) (.app _ (wrap j (first k)).discard) at hh
    unfold Term.discard shift at hh
    rw [wrapRen _ (firstRen k)] at hh
    exact hh

def copied (j : Nat) := Term.app (trail j (.var 0)) dup.discard

def altered (j k : Nat) :=
  Term.app (.app (.var 2) (copied j)) (.app dup (.app (fill 1 (copied j) k) ident))

theorem fillSub (y k : Nat) (v : Term) (σ : Nat → Term) :
    (fill y v k).subst σ = add (σ y) (v.subst σ) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fill,subst,ih,add,subst]

theorem failure (j k n : Nat) :
    ¬ Typable n (.app (.lam (altered j k)) (wrap j (first k))) := by
  intro a
  have b := (a.step .root).argument
  change Typable n (.app dup (.app
      ((fill 1 (copied j) k).subst (single (wrap j (first k)))) ident)) at b
  rw [fillSub,copied,subst,trailSub] at b
  have f := Binding.feeding j (first k)
  rw [Binding.feedClosed j (Silent.firstScoped k)] at f
  have r := addRun ((Run.fn (v := dup.discard) ⟨_,f⟩)) (.var 0) k
  obtain ⟨_,u⟩ := ((r.trans (arrive k dup.discard (.var 0))).fn (v := ident)).arg (v := dup)
  exact Hide.noLoop n ((b.steps u).step (.arg .root))

theorem arityWrap (j k : Nat) : arity (wrap j (first k)) = j+1+k := by
  induction j with
  | zero => simp [wrap,arityFirst,Nat.add_comm]
  | succ j ih => rw [wrap,arity,ih]; omega

theorem extra (j : Nat) (a : Term) : Call 0 j (.app (trail j (.var 0)) a) := by
  cases j with
  | zero => exact .one
  | succ j =>
    apply Call.more
    simpa [trail] using withTrail (Call.one (i := 0) (v := ident)) j

/-- At every copied length j+1 and order n=k+2, k trailing holes
fail even though the arity condition holds with equality. -/
theorem sharp (j k : Nat) :
    ∃ t u v s, (start j k).shift = .app (.lam t) s ∧ arity s = j+1+k ∧
      Source j 1 0 id t v ∧ Target j k 0 1 v t u ∧
      Typable (k+2) (start j k) ∧ ¬ Typable (k+2) (.app (.lam u) s) := by
  unfold start shift testBody
  simp only [ren,trailRen,wrapRen _ (firstRen k)]
  refine ⟨_,altered j k,copied j,wrap j (first k),rfl,arityWrap j k,?_,?_,success j k,failure j k _⟩
  · have s := Source.here (ρ := id) (y := 1) (extra j dup.discard)
    rw [renId] at s
    exact .fn (.arg s)
  · exact .arg (.arg (.fn (.here (withTrail (extra j ident) k))))

end FrontierResearch.Prefix
