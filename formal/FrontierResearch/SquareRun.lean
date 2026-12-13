import FrontierResearch.HiddenExact

namespace FrontierResearch.Square
open Term Hide Silent

/-- λz. x z (λa.f), λu. u (λz. x z (λa.f)) b, then λx over that body.
Shift both operands through every new binder, even for open inputs. -/
def arm (f x : Term) : Term :=
  .lam (.app (.app x.shift (.var 0)) f.shift.discard)

def shell (f b x : Term) : Term :=
  .lam (.app (.app (.var 0) (arm f.shift x.shift)) b.shift)

def body (f b : Term) := shell f.shift b.shift (.var 0)
def value (f b : Term) := Term.lam (body f b)

theorem throughRen (t : Term) (ρ : Nat → Nat) :
    t.shift.ren (liftIndex ρ) = (t.ren ρ).shift := by
  unfold Term.shift
  rw [renComp,renComp]
  rfl

theorem throughSub (t : Term) (σ : Nat → Term) :
    t.shift.subst (liftTerms σ) = (t.subst σ).shift :=
  renSub t (τ := σ) (π := Nat.succ) (ρ := Nat.succ) (fun _ => rfl)

theorem lifted (f b : Term) : (value f b).shift = value f.shift b.shift := by
  change (value f b).ren Nat.succ = _
  simp only [value,body,shell,arm,Term.discard,ren,throughRen,liftIndex]

theorem applyValue (f b x : Term) :
    Beta (.app (value f b) x) [] (shell f b x) := by
  have p := Beta.root (b := body f b) (u := x)
  simp only [body,shell,arm,Term.discard,subst,throughSub,eraseArgument,liftTerms,single] at p
  exact p

theorem applyShell (f b x y : Term) :
    Beta (.app (shell f b x) y) [] (.app (.app y (arm f x)) b) := by
  have p := Beta.root (b := .app (.app (.var 0) (arm f.shift x.shift)) b.shift) (u := y)
  simp only [arm,Term.discard,subst,throughSub,eraseArgument,single] at p
  exact p

theorem inside (f b : Term) :
    Steps 3 (.app (.app (value f b) (.var 0)) f.discard) (.app f b) := by
  have p := Beta.root (b := f.shift) (u := arm f (.var 0))
  rw [eraseArgument] at p
  exact .cons (.fn (applyValue ..)) (.cons (applyShell ..) (.cons (.fn p) .nil))

def exposed (f b : Term) : Term :=
  .lam (.app (.app (.var 0) (.lam (.app f.shift.shift b.shift.shift))) b.shift)

theorem expose (f b : Term) :
    Steps 4 (.app (value f b) (value f b)) (exposed f b) := by
  refine .cons (applyValue ..) ?_
  unfold shell arm exposed
  rw [lifted,lifted]
  suffices ∀ {k s t}, Steps k s t →
      Steps k (.lam (.app (.app (.var 0) (.lam s)) b.shift))
        (.lam (.app (.app (.var 0) (.lam t)) b.shift)) from
    this (inside _ _)
  intro k s t h
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (.body (.fn (.arg (.body s)))) ih

theorem extract (pos : 1 ≤ n) (h : Typable n (exposed f b)) : Typable n (.app f b) := by
  have strip {t} (d : Typable n (Term.shift t)) : Typable n t := by
    obtain ⟨_,_,c,r⟩ := d
    exact ⟨_,_,leavesClean _,Uniform.shiftBack pos r c⟩
  exact strip (strip h.body.function.argument.body)

theorem recover (pos : 1 ≤ n) (h : Typable n (.app (value f b) (value f b))) :
    Typable n (.app f b) :=
  extract pos (h.steps (expose f b))

end FrontierResearch.Square
