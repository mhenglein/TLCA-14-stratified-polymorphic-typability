import FrontierResearch.Input

namespace FrontierResearch.Term

def liftIndex (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Nat → Nat) : Term → Term
  | .var i => .var (ρ i)
  | .lam t => .lam (ren (liftIndex ρ) t)
  | .app s t => .app (ren ρ s) (ren ρ t)

abbrev shift := ren Nat.succ

def liftTerms (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => (σ i).shift

def subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .lam t => .lam (t.subst (liftTerms σ))
  | .app s t => .app (s.subst σ) (t.subst σ)

def single (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i

end FrontierResearch.Term
