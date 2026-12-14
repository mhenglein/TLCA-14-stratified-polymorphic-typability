import FrontierResearch.DomainChainExact

namespace FrontierResearch.DomainChain
open Ty Term Hide TransferBound

/-- The tracking form v (f u) (f w) has one free head v. -/
def pair (u w : Term) :=
  Term.app (.app (.var 1) (.app (.var 0) u)) (.app (.var 0) w)

def twice := Term.app ident ident

theorem positive (le : 4 ≤ n) :
    Swap (.app dup (.lam (pair ident twice))) (.app dup (.lam (pair twice ident))) ∧
    Typable n (.app dup (.lam (pair twice ident))) := by
  have s : Swap (.app dup (.lam (pair ident twice))) (.app dup (.lam (pair twice ident))) :=
    .root .here (.both (.right .atCall) .atCall)
  refine ⟨s,s.keep ?_⟩
  let X := Ty.arr (.atom 0) (.atom 0)
  let Y := Ty.arr (result 0) (.arr (result 0) (result 0))
  let F := Ty.arr X (result 0)
  have c : Closed X := ⟨trivial,trivial⟩
  have cy : Closed Y := ⟨resultOk 0,resultOk 0,resultOk 0⟩
  have cy' : Y.ok (.fresh 0) := ⟨resultFresh 0 0,resultFresh 0 0,resultFresh 0 0⟩
  have i : Deriv n [F,Y] ident X := .lam trivial (.var rfl)
  have a : Deriv n [F,Y] twice X := .app (.lam c (.var rfl)) i
  have f : Deriv n [F,Y] (.var 0) F := .var rfl
  have r : Deriv n [Y] (.lam (pair ident twice)) (scheme 0 1) :=
    .gen (x := 0) (a := shape 0 (.atom 0) 1) (by simp [Clean,cy'])
      (.lam (a := F) ⟨c,resultOk 0⟩ (.app (.app (.var rfl) (.app f i)) (.app f a)))
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have f' := instanceAt (k := 0) (h := 1) le (a := base 0 polyId) ⟨p,p⟩
  rw [matchUp] at f'
  have g : Clean (.scope 0) [Y] := by simp [Clean,cy]
  have d : Deriv n [] dup (.arr (scheme 0 1) (result 0)) :=
    .lam (r.closed g) (.app f' (instanceAt le p))
  exact ⟨_,_,g,.app (weakenClosed d) r⟩

def singleUse := Term.app (.var 0) ident
def unshared (u w : Term) :=
  Term.app (.app (.var 1) (.app (.app (.var 0) u) dup)) (.app (.var 0) w)

def test (u w : Term) := Term.app (.lam singleUse) (.lam (unshared u w))

/-- Dropping self-use would turn a member into a term exposing Ω. -/
theorem negative (pos : 2 ≤ n) :
    ¬ SelfCall 0 singleUse ∧ Exchange (unshared ident dup) (unshared dup ident) ∧
    Typable n (test ident dup) ∧ ¬ Typable n (test dup ident) := by
  refine ⟨?_,.both (.right (.left .atCall)) .atCall,?_,?_⟩
  · intro h
    cases h with
    | left z => cases z
    | right z => cases z with | under t => cases t
  · have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    let B := Ty.arr polyId polyId
    have cb : Closed B := ⟨cp,cp⟩
    let Y := Ty.arr B (.arr B B)
    have cy : Closed Y := ⟨cb,cb,cb⟩
    have f : Deriv n [polyId,Y] (.var 0) polyId := .var rfl
    have takeD {t : Term} (d : Deriv n [polyId,Y] t polyId) :
        Deriv n [polyId,Y] (.app t dup) B :=
      .app (.inst (b := .arr (.ref 0) (.ref 0)) (u := B) d pos cb) (weakenClosed (db pos))
    have r : Deriv n [Y] (.lam (unshared ident dup)) (.arr polyId B) :=
      .lam cp (.app (.app (.var rfl) (takeD (useI pos f))) (takeD f))
    exact ⟨[Y],_,by simp [Clean,cy],.app (.lam (a := .arr polyId B) ⟨cp,cb⟩
      (.app (.var rfl) (weakenClosed (identityType n)))) r⟩
  · intro h
    have v := ((h.step .root).step .root).function.argument
    exact noLoop n (v.step (.fn .root))

end FrontierResearch.DomainChain
