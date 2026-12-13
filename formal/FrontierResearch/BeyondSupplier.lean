import FrontierResearch.RedirectStep
import FrontierResearch.HiddenLock

namespace FrontierResearch.Beyond
open FrontierResearch
open Term Ty
open FrontierResearch.Hide
open FrontierResearch.Redirect
open FrontierResearch.Switch

/-- The body of `lambda a z_1 ... z_k. a I`, below the outer `a` binder.
The index of `a` increases as the ignored binders are introduced. -/
def delayApply (i k : Nat) : Term :=
  match k with
  | 0 => .app (.var i) ident
  | k+1 => .lam (delayApply (i+1) k)

/-- A non-projection supplier.  It has `k+1` leading arguments and then
applies its first argument to the identity. -/
def supplier (k : Nat) : Term := .lam (delayApply 0 k)

def wrapped (t : Term) : Term := .lam t

def box (k : Nat) (u v : Term) : Term :=
  .app (.lam (Hide.body k u v)) (supplier k)

def beyond (k : Nat) (t : Term) : Term :=
  box k (wrapped (payload t)) (wrapped dummy)

theorem delayApply_arity (i k : Nat) : arity (delayApply i k) = k := by
  induction k generalizing i with
  | zero => simp [delayApply,arity]
  | succ k ih => simp [delayApply,arity,ih]

theorem delayApply_scoped (i k : Nat) :
    Scoped (i+1) (delayApply i k) := by
  induction k generalizing i with
  | zero =>
    simp only [delayApply,Scoped]
    exact ⟨Nat.lt_succ_self _, by simp [ident,Scoped]⟩
  | succ k ih =>
    simp only [delayApply,Scoped]
    exact ih (i := i+1)

theorem supplier_arity (k : Nat) : arity (supplier k) = k+1 := by
  simp [supplier,arity,delayApply_arity]

theorem supplier_scoped (k : Nat) : Scoped 0 (supplier k) := by
  exact delayApply_scoped 0 k

theorem delayApply_ne_delay (i k : Nat) :
    delayApply i k ≠ delay i k := by
  induction k generalizing i with
  | zero => simp [delayApply,delay]
  | succ k ih =>
    intro h
    apply ih (i := i+1)
    exact Term.lam.inj h

theorem supplier_ne_projection (k : Nat) : supplier k ≠ first k := by
  intro h
  apply delayApply_ne_delay 0 k
  exact Term.lam.inj h

theorem trailCall (k : Nat) (v : Term) :
    Call 0 k (trail k (.app (.var 0) v)) := by
  have aux : ∀ (j : Nat) (t : Term), Call 0 j t →
      Call 0 (j+k) (trail k t) := by
    intro j t h
    induction k generalizing j t with
    | zero => change Call 0 j t; exact h
    | succ k ih =>
      simpa [trail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (j := j+1) (t := .app t ident) (.more h))
  simpa using (aux 0 (.app (.var 0) v) .one)

def sourceTake (k : Nat) (u v : Term) :
    Take 1 0 id (Hide.body k u v) (u.ren id) :=
  .arg .here

def redirectedBody (k : Nat) (u v : Term) : Term :=
  .app (.app (feed 0 1 (u.ren id) k) ident) (.app (.var 0) u)

def targetPut (k : Nat) (u v : Term) :
    Put k 0 1 (u.ren id) (Hide.body k u v)
      (redirectedBody k u v) := by
  change Put k 0 1 (u.ren id)
    (.app (.app (trail k (.app (.var 0) v)) ident) (.app (.var 0) u))
    (.app (.app (feed 0 1 (u.ren id) k) ident) (.app (.var 0) u))
  have h : Put k 0 1 (u.ren id)
      (trail k (.app (.var 0) v)) (feed 0 1 (u.ren id) k) :=
    .here (trailCall k v)
  have h' : Put k 0 1 (u.ren id)
      (.app (trail k (.app (.var 0) v)) ident)
      (.app (feed 0 1 (u.ren id) k) ident) := .fn h
  exact .fn h'

def redirectedBox (k : Nat) (u v : Term) : Term :=
  .app (.lam (redirectedBody k u v)) (supplier k).shift

def callWith (k : Nat) (f u y : Term) : Term :=
  match k with
  | 0 => .app f u
  | k+1 => .app (callWith k f u y) y

theorem feedAfter (k : Nat) (s u : Term) (cu : Scoped 0 u) :
    (feed 0 1 (u.ren id) k).subst (single s) =
      callWith k s u (.var 0) := by
  induction k with
  | zero =>
    simp only [feed,callWith,Term.subst,single,Term.renId]
    rw [cu.keepSub (fun i h => (Nat.not_lt_zero i h).elim)]
  | succ k ih =>
    simp only [feed,callWith,Term.subst,single]
    rw [ih]

theorem trailRen (k : Nat) (t : Term) (ρ : Nat → Nat)
    (hi : ident.ren ρ = ident) :
    (trail k t).ren ρ = trail k (t.ren ρ) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [trail]
    rw [ih]
    change trail k (.app (t.ren ρ) (ident.ren ρ)) = _
    rw [hi]

theorem redirectChange (le : n ≤ k+1)
    (cu : Scoped 0 u) (cv : Scoped 0 v) :
    Change n 0 (box k u v).shift (redirectedBox k u v) := by
  unfold box redirectedBox Hide.body
  simp only [Term.shift, Term.ren]
  have hu : u.ren (liftIndex Nat.succ) = u :=
    cu.keepRen (fun i h => (Nat.not_lt_zero i h).elim)
  have hv : v.ren (liftIndex Nat.succ) = v :=
    cv.keepRen (fun i h => (Nat.not_lt_zero i h).elim)
  have hi : ident.ren (liftIndex Nat.succ) = ident := by
    apply (show Scoped 0 ident from by simp [ident,Scoped]).keepRen
    intro i h
    exact (Nat.not_lt_zero i h).elim
  have ht : (trail k ((Term.var 0).app v)).ren (liftIndex Nat.succ) =
      trail k ((Term.var 0).app v) := by
    rw [trailRen k _ _ hi]
    congr 1
    simp [Term.ren, liftIndex, hv]
  rw [ht, hi, hu]
  change Change n 0
    (.app (.lam (Hide.body k u v)) (supplier k).shift)
    (.app (.lam (redirectedBody k u v)) (supplier k).shift)
  apply Change.root (k := k) le
  · rw [arityRen]
    rw [supplier_arity]
    exact Nat.le_refl _
  · exact sourceTake k u v
  · exact targetPut k u v

theorem redirectBox (pos : 1 ≤ n) (le : n ≤ k+1)
    (cu : Scoped 0 u) (cv : Scoped 0 v)
    (h : Typable n (box k u v)) :
    Typable n (redirectedBox k u v) := by
  exact Redirect.redirect (redirectChange le cu cv) pos h

end FrontierResearch.Beyond
