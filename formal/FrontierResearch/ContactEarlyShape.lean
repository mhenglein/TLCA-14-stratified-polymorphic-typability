import FrontierResearch.TermSubst

/-! Syntactic necessary conditions for sharing a function. A false test
here means that this particular obstruction was not found. -/
namespace FrontierResearch.Contact.Early

def repeats (i : Nat) : Term → Bool
  | .var _ => false
  | .lam b => repeats (i+1) b
  | .app f a => (decide (f = .var i) && decide (a = .var i)) || repeats i f || repeats i a

def calls (i : Nat) : Term → Bool
  | .var _ => false
  | .lam b => calls (i+1) b
  | .app f a => decide (f = .var i) || calls i f || calls i a

def feed (i : Nat) : Term → Option Nat
  | .var j => if i = j then some 0 else none
  | .app f _ => (feed i f).map Nat.succ
  | .lam _ => none

/-- Return (extra binders, arguments) if the head is the selected input. -/
def profile (i : Nat) : Term → Option (Nat × Nat)
  | .lam b => (profile (i+1) b).map fun (p,k) => (p+1,k)
  | t => (feed i t).map fun k => (0,k)

def blocked (n : Nat) (b : Term) :=
  (decide (n ≤ 2) && calls 0 b) ||
    match profile 0 b with
    | none => false
    | some (p,k) => decide ((k = 0 ∧ n ≤ p+1) ∨ (k ≤ p ∧ n ≤ k+1))

def localTest (n : Nat) : Term → Term → Bool
  | .lam m, .lam b => repeats 0 m && blocked n b
  | _, _ => false

def barrier (n : Nat) : Term → Bool
  | .var _ => false
  | .lam b => barrier n b
  | .app f a => localTest n f a || barrier n f || barrier n a

/-- One leftmost contraction. Include bodies and arguments. -/
def step : Term → Option Term
  | .var _ => none
  | .lam b => (step b).map Term.lam
  | .app (.lam b) a => some (b.subst (Term.single a))
  | .app f a => match step f with
    | some g => some (.app g a)
    | none => (step a).map (Term.app f)

end FrontierResearch.Contact.Early
