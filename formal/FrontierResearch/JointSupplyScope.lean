import FrontierResearch.JointSupplyEnv

namespace FrontierResearch.JointSupply
open Ty MixedLower

/-- Only functions can lack support. The two rules ask different
questions of the actual calls in the receiver. -/
def Available (n : Nat) (y : Ty) : Role Series → Prop
  | .head r d => HeadSupport n y r d
  | .input _ => Supports (n-2) y
  | _ => True

def Missing (n : Nat) (s : Modes m) (Γ : List Ty) (a : Fin m → Series) (i : Fin m) :=
  ∃ y, Γ[i.val]? = some y ∧ ¬ Available n y ((s i).map a)

theorem Missing.next (v : Missing n s Γ a i) :
    Missing n (extend s role) (t::Γ) (push u a) i.succ := by
  obtain ⟨y,e,f⟩ := v
  refine ⟨y,e,?_⟩
  cases h : s i <;> rw [h] at f <;> simpa [extend,h,Role.map] using f

theorem Missing.pair (v : Missing n s Γ a i) :
    Missing n (double s) (z::t::Γ) (push w (push u a)) i.succ.succ := by
  obtain ⟨y,e,f⟩ := v
  refine ⟨y,e,?_⟩
  cases h : s i <;> rw [h] at f <;> simpa [double,h,Role.map] using f

theorem available {s : Modes m} {i : Fin m}
    (e : Γ[i.val]? = some y) (u : s i = role) (p : Available n y (role.map a)) :
    ¬ Missing n s Γ a i := by
  rintro ⟨t,h,k⟩
  rw [e] at h
  cases h
  rw [u] at k
  exact k p

def Controlled (n : Nat) (s : Modes m) (Γ : List Ty) (a : Fin m → Series) (e : Expr m) :=
  ∀ i, Missing n s Γ a i → Absent e i

theorem Controlled.bind (h : Controlled n s Γ a e)
    (k : Controlled n (extend s role) (t::Γ) (push u a) f) :
    Controlled n s Γ a (.bind e f) :=
  fun i v => ⟨h i v,k i.succ v.next⟩

def Lower (n : Nat) (s : Modes m) (t : Term) (e : Expr m) :=
  ∀ ⦃Γ a b q⦄, Env n (From n) s Γ a → Clean (.scope 0) Γ → TrimEnv n Γ →
    Reduced n Γ t b q → Read n a e (witness n b) ∧ Controlled n s Γ a e

def dummy (n : Nat) := pad n ⟨1,fun _ _ => False,fun _ => False⟩

theorem dummyValid (pos : 1 ≤ n) : Valid n (dummy n) :=
  (padGood (a := ⟨1,fun _ _ => False,fun _ => False⟩) pos ⟨⟨fun _ _ z => z.elim,fun _ _ _ z => z.elim⟩,Nat.zero_lt_one⟩).1

theorem dummyMarked (n) : Present (dummy n) := padPresent ..

theorem headUsed {s : Modes m} {a : Fin m → Series} {i : Fin m}
    (v : Env n (From n) s Γ a) (pos : 1 ≤ n)
    (it : Lower n (extend s (.head i d)) t e) (seen : ¬ Absent e 0)
    (c : Clean (.scope 0) (y::Γ)) (g : TrimEnv n (y::Γ))
    (h : Reduced n (y::Γ) t b q) : HeadSupport n y (a i) d := by
  apply Classical.byContradiction
  intro bad
  have w := v.extendAt (y := y) (t := .head i d) (dummyValid pos) (dummyMarked _)
    (fun sup => (bad sup).elim)
  apply seen
  apply (it w c g h).2 0
  refine ⟨y,rfl,?_⟩
  simpa [extend,Role.map,Available] using bad

/-- No preliminary choice of an occurrence is needed. If no opening
supported this name, the receiver could be read with two arbitrary
rows. The control condition would then forbid its mandatory check. -/
theorem used {s : Modes m} (v : Env (p+2) (From (p+2)) s Γ a)
    (it : Lower (p+2) (double s) t e) (seen : ¬ Absent e 1)
    (c : Clean (.scope 0) (.atom 0 :: y :: Γ)) (g : TrimEnv (p+2) (.atom 0 :: y :: Γ))
    (h : Reduced (p+2) (.atom 0 :: y :: Γ) t b q) : Supports p y := by
  apply Classical.byContradiction
  intro bad
  have val := dummyValid (show 1 ≤ p+2 by omega)
  have mark := dummyMarked (p+2)
  have w := v.pair (u := .atom 0) (y := y) val mark val mark
    (fun sup => (bad sup).elim) True.intro
  exact seen ((it w c g h).2 1 ⟨y,rfl,bad⟩)

end FrontierResearch.JointSupply
