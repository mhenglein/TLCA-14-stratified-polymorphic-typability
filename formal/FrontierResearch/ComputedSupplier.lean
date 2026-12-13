import FrontierResearch.RedirectSharp

namespace FrontierResearch.Computed
open Term Ty Hide Redirect Switch Relay

/-- λa z₁ ... zₖ. a I. Count the ignored binders using the same
index convention as for the usual first projection. -/
def delayApply (i : Nat) : Nat → Term
  | 0 => .app (.var i) ident
  | k+1 => .lam (delayApply (i+1) k)

def supplier (k : Nat) := Term.lam (delayApply 0 k)

def box (k : Nat) (u v : Term) :=
  Term.app (.lam (Hide.body k u v)) (supplier k)

def program (k : Nat) (t : Term) := box k (payload t).discard dummy.discard

def target (k : Nat) (u : Term) :=
  Term.app (.lam (.app (.app (feed 0 1 u k) ident) (.app (.var 0) u))) (supplier k)

theorem delayed (i k : Nat) :
    Scoped (i+1) (delayApply i k) ∧ Final (delayApply i k) ∧
    arity (delayApply i k) = k ∧ ∀ j, delayApply i k ≠ delay 0 j := by
  have no (i j k l : Nat) : delayApply i k ≠ delay j l := by
    induction k generalizing i j l with
    | zero => cases l <;> simp [delayApply,delay]
    | succ k ih =>
      cases l with
      | zero => simp [delayApply,delay]
      | succ l => exact fun h => ih _ _ _ (Term.lam.inj h)
  suffices Scoped (i+1) (delayApply i k) ∧ Final (delayApply i k) ∧ arity (delayApply i k) = k from
    ⟨this.1,this.2.1,this.2.2,no i 0 k⟩
  induction k generalizing i with
  | zero => exact ⟨⟨Nat.lt_succ_self _,Nat.zero_lt_succ _⟩,Final.var.app (.lam .var) rfl,rfl⟩
  | succ k ih =>
    obtain ⟨c,f,a⟩ := ih (i+1)
    exact ⟨c,f.lam,congrArg Nat.succ a⟩

theorem actions (k : Nat) (t : Term) :
    Scoped 0 (program k t) ∧ Final (Hide.body k (payload t).discard dummy.discard) ∧
      Final (supplier k) ∧ ∀ n u, ¬ SwapStep n (program k t) u := by
  have fs := (delayed 0 k).2.1.lam
  have x : Final (.app (.var 0) dummy.discard) := Final.var.app (.lam (.lam (.lam (.lam .var)))) rfl
  have y : Final (payload t).discard := ((payloadForm t).2.1.renamed Nat.succ).lam
  have a : Final (Hide.body k (payload t).discard dummy.discard) :=
    ((normalTrail k x rfl).app (.lam .var) (flatTrail _ rfl)).app (Final.var.app y rfl) rfl
  have u : Scoped 1 (payload t).discard := (payloadForm t).1.ren (by simp)
  have v : Scoped 1 dummy.discard := Nat.zero_lt_succ _
  refine ⟨⟨⟨⟨closedTrail k (u := .app (.var 0) _) ⟨Nat.zero_lt_one,v⟩,Nat.zero_lt_succ _⟩,
    Nat.zero_lt_one,u⟩,(delayed 0 k).1⟩,a,fs,?_⟩
  intro n u p
  have swapRedex {z r} (h : SwapStep n z r) : ∃ j w, Beta z j w := by
    induction h with
    | root => exact ⟨_,_,.root⟩
    | fn _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.fn e⟩
    | arg _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.arg e⟩
    | body _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.body e⟩
  generalize eq : program k t = w at p
  cases p with
  | root =>
    exact (delayed 0 k).2.2.2 _ (Term.lam.inj (Term.app.inj eq).2)
  | fn h =>
    obtain ⟨_,_,e⟩ := swapRedex h
    exact a.lam ((Term.app.inj eq).1.symm ▸ e)
  | arg h =>
    obtain ⟨_,_,e⟩ := swapRedex h
    rw [← (Term.app.inj eq).2] at e
    exact fs e
  | body => cases eq

theorem act (le : n ≤ k+1) (c : Scoped 0 u) (d : Scoped 0 v) : Step n (box k u v) (target k u) := by
  have widen {a} (p : Scoped 0 a) : Scoped 1 a :=
    (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp p) (by decide))
  have sc : Scoped 0 (box k u v) :=
    ⟨⟨⟨closedTrail k (u := .app (.var 0) _) ⟨Nat.zero_lt_one,widen d⟩,
      Nat.zero_lt_succ _⟩,Nat.zero_lt_one,widen c⟩,(delayed 0 k).1⟩
  rw [Step,show (box k u v).shift = box k u v from sc.keepRen (by simp)]
  have b : Call 0 k (trail k (.app (.var 0) v)) := by
    simpa using withTrail (Call.one (i := 0) (v := v)) k
  refine .root le ?_ ?_ (.fn (.fn (.here b)))
  · simp [supplier,arity,(delayed 0 k).2.2.1]
  · apply Take.arg
    simpa only [renId] using (Take.here (y := 1) (i := 0) (ρ := id) (u := u))

theorem delayShift (i k : Nat) (ρ : Nat → Nat) :
    (delayApply i k).ren ρ = delayApply (ρ i) k := by
  induction k generalizing i ρ with
  | zero => rfl
  | succ k ih => rw [delayApply,ren,ih,delayApply]; rfl

theorem delivers (k : Nat) (u y : Term) :
    Run (add y (.app (supplier k) u) k) (.app u ident) := by
  apply (addRun (Run.one (Beta.root (b := delayApply 0 k) (u := u))) y k).trans
  suffices ∀ i σ, Run (add y ((delayApply i k).subst σ) k) (.app (σ i) ident) from
    this 0 (single u)
  induction k with
  | zero => exact fun _ _ => .refl _
  | succ k ih =>
    intro i σ
    have e : (delayApply i (k+1)).subst σ = ((delayApply i k).subst σ).discard := by
      rw [delayApply,subst,← delayShift i k Nat.succ,
        renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]
    rw [e,addMore]
    have b := Beta.root (b := ((delayApply i k).subst σ).shift) (u := y)
    rw [eraseArgument] at b
    exact (addRun (.one b) y k).trans (ih _ _)

theorem recover (pos : 1 ≤ n) (le : n ≤ k+1) (h : Typable n (program k t)) :
    Typable n t := by
  have c : Scoped 0 (payload t).discard := (payloadForm t).1.ren (by simp)
  have d : Scoped 0 dummy.discard := Nat.zero_lt_succ _
  have p := ((redirect (act le c d) pos h).step .root).function
  rw [subst,fed,c.keepSub (by simp)] at p
  obtain ⟨_,e⟩ := (delivers k (payload t).discard (.var 0)).fn (v := ident)
  have a := (p.steps e).step (.fn .root)
  rw [eraseArgument] at a
  exact unpack pos a

end FrontierResearch.Computed
