import FrontierResearch.PrefixSharp

namespace FrontierResearch.Used
open Term Hide Switch Relay

def ignore : Nat → Term → Term
  | 0, t => t
  | k+1, t => (ignore k t).discard

/-- After j more functions, apply the selected argument to the
accumulated expression, via a final function supplied after k gaps. -/
def gather : Nat → Nat → Term → Term
  | 0, k, z => .lam (ignore k (.lam (.app (.var 1) (.app (.var 0) z.shift.shift))))
  | j+1, k, z => .lam (gather j k (.app (.var 0) z.shift))

def supplier (j k : Nat) := Term.lam (gather j k (.var 0))

def body (j k : Nat) (t : Term) :=
  let h := trail (j+1) (.var 0)
  Term.app (.app (trail k (.app h dummy)) ident) (.app h (payload t))

def program (j k : Nat) (t : Term) := Term.app (.lam (body j k t)) (supplier j k)

theorem shiftSub (σ : Nat → Term) (v : Term) :
    v.shift.subst (liftTerms σ) = (v.subst σ).shift :=
  renSub v (fun _ => rfl)

theorem ignoreSub (k : Nat) (t : Term) (σ : Nat → Term) :
    (ignore k t).subst σ = ignore k (t.subst σ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ignore,Term.discard,subst,shiftSub,ih]; rfl

theorem gatherSub (j k : Nat) (t : Term) (σ : Nat → Term) :
    (gather j k t).subst σ = gather j k (t.subst σ) := by
  induction j generalizing t σ with
  | zero => rw [gather,subst,ignoreSub,subst,subst,subst,subst,subst,shiftSub,shiftSub]; rfl
  | succ j ih => rw [gather,subst,ih,subst,shiftSub]; rfl

theorem gatherForm (j k : Nat) (f : Final z) (s : Scoped d z) :
    Scoped d (gather j k z) ∧ Final (gather j k z) ∧ arity (gather j k z) = j+k+2 := by
  have up {a : Term} {i : Nat} (h : Scoped i a) : Scoped (i+1) a.shift :=
    h.ren (fun _ e => Nat.succ_lt_succ e)
  have ig {t : Term} {i : Nat} (a : Scoped i t) (b : Final t) (r : arity t = 1) :
      Scoped i (ignore k t) ∧ Final (ignore k t) ∧ arity (ignore k t) = k+1 := by
    induction k with
    | zero => exact ⟨a,b,r⟩
    | succ k ih =>
      refine ⟨up ih.1,(ih.2.1.renamed Nat.succ).lam,?_⟩
      rw [ignore,Term.discard,arity,shift,arityRen,ih.2.2]
  induction j generalizing z d with
  | zero =>
    have b := ig (i := d+1)
      (t := .lam (.app (.var 1) (.app (.var 0) z.shift.shift)))
      ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),Nat.zero_lt_succ _,up (up s)⟩
      ((Final.var.app (Final.var.app ((f.renamed _).renamed _) rfl) rfl).lam) rfl
    exact ⟨b.1,b.2.1.lam,by rw [gather,arity,b.2.2];omega⟩
  | succ j ih =>
    have b := ih (d := d+1) (z := .app (.var 0) z.shift)
      (Final.var.app (f.renamed _) rfl) ⟨Nat.zero_lt_succ _,up s⟩
    exact ⟨b.1,b.2.1.lam,by rw [gather,arity,b.2.2];omega⟩

theorem operands (j k : Nat) (t : Term) :
    Scoped 0 (program j k t) ∧ Final (body j k t) ∧ Final (supplier j k) := by
  have s := gatherForm j k (z := .var 0) (d := 1) .var Nat.zero_lt_one
  have u : Scoped 1 (payload t) := (scopedIff _).mpr
    (Nat.le_trans ((scopedIff _).mp (payloadForm t).1) (by decide))
  have c := closedTrail (j+1) (u := .var 0) (d := 1) Nat.zero_lt_one
  have f := normalTrail (j+1) (u := .var 0) .var rfl
  have e := flatTrail (j+1) (u := .var 0) rfl
  have l := f.app (a := dummy) (.lam (.lam (.lam .var))) e
  exact ⟨⟨⟨⟨closedTrail k (u := .app _ dummy) ⟨c,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩,
    c,u⟩,s.1⟩,((normalTrail k l rfl).app (.lam .var) (flatTrail _ rfl)).app
      (f.app (payloadForm t).2.1 e) rfl,s.2.1.lam⟩

end FrontierResearch.Used
