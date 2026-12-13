import FrontierResearch.ContactEarlyShape

/-! A small sufficient recognizer.  It accepts every beta-normal term and
the one additional family whose duplicate root contracts to a normal term at
the requested arity threshold. -/
namespace FrontierResearch.Contact.Early
open FrontierResearch Term

def duplicate : Term := .lam (.app (.var 0) (.var 0))

def arity : Term → Nat
  | .lam t => arity t + 1
  | _ => 0

def twoCost (a z : Term) := if arity z < arity a then 2 else arity a + 1

mutual
  def neutral : Term → Bool
    | .var _ => true
    | .lam _ => false
    | .app f a => neutral f && normal a

  def normal : Term → Bool
    | .var _ => true
    | .lam t => normal t
    | .app (.lam _) _ => false
    | .app f a => neutral f && normal a
end

def accept (n : Nat) (t : Term) : Bool :=
  normal t || match t with
    | .app f (.lam b) =>
        if f = duplicate then
          let z := b.subst (single (.lam b))
          normal z && decide (twoCost (.lam b) z ≤ n)
        else false
    | _ => false

end FrontierResearch.Contact.Early
