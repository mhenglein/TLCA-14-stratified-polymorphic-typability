import FrontierResearch.TransferBoundArity

namespace FrontierResearch.TransferBound
open Term Ty Hide

/-- Even a long result can depend on a shallow domain. These e
lambdas add no cost to the type variable shared between a and q. -/
def supply (k e : Nat) :=
  Term.lam (Used.ignore k (.lam (Used.ignore e (.app (.var 1) (.var 0)))))

def B := Ty.arr polyId polyId

def route (k e : Nat) (a : Ty) := Ty.arr (.arr a B) (pad k (.arr a (pad e B)))

def scheme (k e : Nat) := Ty.all ((route k e (.atom 0)).close 0 0)

theorem closedB : Closed B :=
  ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,⟨Nat.zero_lt_one,Nat.zero_lt_one⟩⟩

theorem scope (k e : Nat) : Scoped 0 (supply k e) :=
  ignoreScope _ (d := 1) (t := .lam _) (ignoreScope _ (d := 2)
    (t := .app (.var 1) (.var 0)) ⟨Nat.lt_succ_self 1,Nat.zero_lt_succ _⟩)

theorem length (k e : Nat) : arity (supply k e) = k+e+2 := by
  rw [supply,arity,ignoreArity,arity,ignoreArity]
  change k + (e + 0 + 1) + 1 = _
  omega

theorem discard (c : Clean (.scope 0) Γ) (h : Deriv n Γ t a) (k : Nat) :
    Deriv n Γ (Used.ignore k t) (pad k a) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩ (ih.shift c)

theorem supplier (n k e : Nat) : Deriv n [] (supply k e) (scheme k e) := by
  have ca : Closed (.arr (.atom 0) B) := ⟨True.intro,closedB⟩
  have c : Clean (.scope 0) [.arr (.atom 0) B] := by simp [Clean,ca]
  have g : Clean (.scope 0) [.atom 0,.arr (.atom 0) B] :=
    List.forall_mem_cons.mpr ⟨True.intro,c⟩
  exact .gen (x := 0) (a := route k e (.atom 0)) (by simp [Clean])
    (.lam ca (discard c (.lam (a := .atom 0) True.intro
      (discard g (.app (.var rfl) (.var rfl)) e)) k))

theorem rear (k e : Nat) (a : Ty) :
    let h := (pad k (.arr (.atom 0) (pad e B))).close 0 0
    openAt a 0 h = pad k (.arr a (pad e B)) ∧ h.level 0 = k+2 := by
  induction k with
  | zero =>
    have f : (pad e B).ok (.fresh 0) := by
      induction e with
      | zero => simp [pad,B,polyId,Ty.ok,Guard.down,Guard.refOK]
      | succ e ih => exact ⟨by simp [polyId,Ty.ok,Guard.down,Guard.refOK],ih⟩
    obtain ⟨o,l⟩ := unchanged (Computed.padOk e closedB) (u := a)
    simp [pad,Ty.close,noClose f,openAt,o,level,l,forkCost]
  | succ k ih =>
    simp [pad,Ty.close,openAt,polyId,level,ih.1,ih.2,forkCost]

theorem openRoute (le : k+3 ≤ n) (d : Deriv n Γ t (scheme k e)) (c : Closed a) :
    Deriv n Γ t (route k e a) := by
  have cost : ((route k e (.atom 0)).close 0 0).level 0 = k+3 := by
    rw [route,Ty.close,level,(rear k e a).2]
    simp [B,polyId,Ty.close,level,forkCost]
  have o : openAt a 0 ((route k e (.atom 0)).close 0 0) = route k e a := by
    rw [route,Ty.close,openAt,(rear k e a).1]
    rfl
  rw [← o]
  exact .inst d (cost ▸ le) c

end FrontierResearch.TransferBound
