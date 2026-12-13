import FrontierResearch.RelayRun
import FrontierResearch.Silent
import FrontierResearch.Joint

namespace FrontierResearch.Column
open Term Relay Switch Uniform

/-- False gives I. True gives a constant returning P_(m+1). -/
def item (m : Nat) (b : Bool) : Term := if b then constant m else ident

/-- Supply the entire row left to right. -/
def feed (m : Nat) : Term → List Bool → Term
  | f, [] => f
  | f, b :: bs => feed m (.app f (item m b)) bs

def twice (m : Nat) (u v : List Bool) :=
  Term.lam (.app (feed m (.var 0) u) (feed m (.var 0) v))

def test (m r k : Nat) (u v : List Bool) :=
  Term.app (twice m u v) (wrap r (first k))

theorem itemClosed (m : Nat) (b : Bool) : Scoped 0 (item m b) := by
  cases b
  · exact Nat.zero_lt_one
  · rw [item,if_pos rfl,constantDiscard]
    exact (Silent.firstScoped _).ren (by simp)

theorem itemFinal (m : Nat) (b : Bool) : Final (item m b) := by
  cases b
  · exact Final.var.lam
  · exact (Silent.firstFinal m).lam

theorem feedAppend (m : Nat) (f : Term) (u v : List Bool) :
    feed m f (u ++ v) = feed m (feed m f u) v := by
  induction u generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem feedSub (m : Nat) (f : Term) (u : List Bool) (σ : Nat → Term) :
    (feed m f u).subst σ = feed m (f.subst σ) u := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => rw [feed,ih,subst,(itemClosed _ _).keepSub (by simp),feed]

theorem flat (z : arity f = 0) (l : List Bool) : arity (feed m f l) = 0 := by
  induction l generalizing f with
  | nil => exact z
  | cons _ _ ih => exact ih rfl

theorem push (z : arity f = 0) (s : UniqueStep f g) (h : Final t) :
    UniqueStep (.app f t) (.app g t) := by
  obtain ⟨p,e,u⟩ := s
  refine ⟨_,.fn e,?_⟩
  intro q v d
  cases d with
  | root => simp [arity] at z
  | fn a => obtain ⟨rfl,rfl⟩ := u a; exact ⟨rfl,rfl⟩
  | arg a => exact (h a).elim

/-- There is a unique redex along this application spine. -/
theorem across (z : arity f = 0) (s : UniqueStep f g) (m : Nat) (l : List Bool) :
    UniqueStep (feed m f l) (feed m g l) := by
  induction l generalizing f g with
  | nil => exact s
  | cons b l ih =>
    exact ih rfl (push z s (itemFinal _ _))

theorem delayEq (i k : Nat) (σ : Nat → Term) :
    (delay i (k+1)).subst σ = ((delay i k).subst σ).discard := by
  rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
  rw [renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]

theorem tailFinal (i k : Nat) (h : Final (σ i)) :
    Final ((delay i k).subst σ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [delayEq]
    exact (ih.renamed Nat.succ).lam

theorem suffix (m i : Nat) (l : List Bool) (h : Final (σ i)) :
    Chain l.length (feed m ((delay i l.length).subst σ) l) (σ i) := by
  induction l with
  | nil => exact .stop h
  | cons b l ih =>
    rw [List.length_cons,delayEq,feed]
    have z := onlyBeta ((tailFinal i l.length h).renamed Nat.succ) (itemFinal m b)
    rw [← show ((delay i l.length).subst σ).shift =
        ((delay i l.length).subst σ).ren Nat.succ from rfl,eraseArgument] at z
    exact .next (across rfl z.unique m l) ih

def route (m : Nat) (l w : List Bool) (f x : Term) :=
  feed m (.app (feed m f l) x) w

theorem routeChain (m : Nat) (l w : List Bool) (h : Final x) :
    Chain (w.length + 1 + l.length)
      (route m l w (wrap l.length (first w.length)) x) x := by
  induction l with
  | nil =>
    have z := onlyBeta (delayFinal 0 w.length) h
    exact .next (across rfl z.unique _ _) (suffix m 0 w (σ := single x) h)
  | cons b l ih =>
    rw [List.length_cons,route,wrap,feed]
    have z := onlyBeta (wrapFinal (Silent.firstFinal w.length) l.length) (itemFinal m b)
    have p := eraseArgument (wrap l.length (first w.length)) (item m b)
    rw [shift,wrapRen _ (firstRen _)] at p
    rw [p] at z
    have e : UniqueStep (feed m (.app (.lam (wrap l.length (first w.length))) (item m b)) l)
        (feed m (wrap l.length (first w.length)) l) := across rfl z.unique _ _
    have a : arity (feed m (.app (.lam (wrap l.length (first w.length))) (item m b)) l) = 0 :=
      flat rfl _
    have r := push a e h
    exact .next (across rfl r _ _) ih

theorem deliver (m : Nat) (l w : List Bool) (x : Term) (h : Final x) :
    Run (route m l w (wrap l.length (first w.length)) x) x :=
  ⟨_,(routeChain m l w h).path.1⟩

theorem feedFinal (h : Final f) (z : arity f = 0) (m : Nat) (l : List Bool) :
    Final (feed m f l) := by
  induction l generalizing f with
  | nil => exact h
  | cons b l ih => exact ih (h.app (itemFinal _ _) z) rfl

theorem singleRedex (m r k : Nat) (u v : List Bool) :
    OnlyRoot (test m r k u v) (.app (feed m (wrap r (first k)) u)
      (feed m (wrap r (first k)) v)) := by
  have s : ∀ u, Final (feed m (.var 0) u) := feedFinal Final.var rfl m
  have e := onlyBeta ((s u).app (s v) (flat rfl _)) (wrapFinal (Silent.firstFinal k) r)
  rw [subst,feedSub,feedSub] at e
  exact e

end FrontierResearch.Column
