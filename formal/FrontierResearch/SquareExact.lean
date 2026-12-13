import FrontierResearch.SquareRun

namespace FrontierResearch.Square
open Term Ty Hide Descent

/-- The result of supplying I to the payload. -/
def result := waitFor 1 answer
def receiver := Ty.arr (.arr bottom result) (.arr port result)
def output := Ty.arr receiver (.arr port result)
def instanceAt (a : Ty) := Ty.arr (.arr a output) output

theorem outputClosed : Closed output := by
  have r : Closed result := waitClosed 1 (b := answer) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have b : Closed port := ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,r⟩
  exact ⟨⟨⟨Nat.zero_lt_one,r⟩,b,r⟩,b,r⟩

theorem receiverType (n : Nat) : Deriv n [] applyI receiver :=
  .lam outputClosed.1.1 (.lam outputClosed.2.1
    (.app (a := polyId) (.var rfl) (weakenClosed (identityType n))))

/-- The input variable z can supply any first domain a. -/
theorem flexible (pos : 2 ≤ n) (h : Typable n t) (ca : Closed a) :
    Deriv n [] (value t) (instanceAt a) := by
  let Γ := [bottom,receiver,Ty.arr a output]
  have z := fromLeaf (show Deriv n Γ (.var 0) bottom from .var rfl) (by omega) ca
  have p : Deriv n Γ (.var 2) (.arr a output) := .var rfl
  have c := Deriv.app (.app (.app p z) (weakenClosed (receiverType n)))
    (weakenClosed (payloadType pos h))
  exact .lam ⟨ca,outputClosed⟩ (.lam outputClosed.1
    (.app (a := .arr bottom result) (.var rfl) (.lam Nat.zero_lt_one c)))

/-- Two syntactically equal copies can choose different domains. -/
theorem separate (pos : 2 ≤ n) :
    Typable n (.app (value t) (value t)) ↔ Typable n t := by
  refine ⟨recover (by omega),fun h => ?_⟩
  have a : Closed (.atom 0) := True.intro
  exact ⟨[],_,by simp [Clean],.app (flexible pos h (a := .arr (.atom 0) output)
    ⟨a,outputClosed⟩) (flexible pos h a)⟩

def scheme := Ty.all (instanceAt (.ref 0))

theorem share (pos : 3 ≤ n) (h : Typable n t) :
    Typable n (.app dup (value t)) := by
  have gen : Deriv n [] (value t) scheme :=
    .gen (x := 0) (a := instanceAt (.atom 0)) (by simp [Clean])
      (flexible (by omega) h True.intro)
  have s : Deriv n [scheme] (.var 0) scheme := .var rfl
  have f : Deriv n [scheme] (.var 0) (instanceAt (.arr (.atom 0) output)) :=
    .inst (u := .arr (.atom 0) output) (b := instanceAt (.ref 0))
      s pos ⟨True.intro,outputClosed⟩
  have u : Deriv n [scheme] (.var 0) (instanceAt (.atom 0)) :=
    .inst (u := .atom 0) (b := instanceAt (.ref 0)) s pos True.intro
  have c : Clean (.scope 0) [] := by simp [Clean]
  exact ⟨[],_,c,.app (.lam (gen.closed c) (.app f u)) gen⟩

theorem shared :
    Typable n (.app dup (value t)) ↔ 3 ≤ n ∧ Typable n t := by
  refine ⟨fun h => ?_,fun h => share h.1 h.2⟩
  have call : Follow 0 1 (body t) := .body (.arg (.body (.fn (.fn .call))))
  have p : 3 ≤ n := barrier .here call h
  exact ⟨p,(separate (by omega)).mp (h.step .root)⟩

/-- A direct test on identical normal operands would suffice. -/
theorem transfer (pos : 2 ≤ n) (p : Term → Prop)
    (test : ∀ v, Scoped 0 v → Final v → (p v ↔ Typable n (.app v v))) (t : Term) :
    p (value t) ↔ Typable n t :=
  (test _ (closed t) (normal t).lam).trans (separate pos)

theorem transferShared (pos : 3 ≤ n) (p : Term → Prop)
    (test : ∀ v, Scoped 0 v → Final v → (p v ↔ Typable n (.app dup v))) (t : Term) :
    p (value t) ↔ Typable n t := by
  rw [test _ (closed t) (normal t).lam,shared,and_iff_right pos]

theorem controls :
    Typable 2 (.app (value ident) (value ident)) ∧
    ¬ Typable 2 (.app dup (value ident)) ∧ Typable 3 (.app dup (value ident)) ∧
    Typable 2 (.app (value (.var 4)) (value (.var 4))) ∧
    ∀ n, ¬ Typable n (.app (value (.app dup dup)) (value (.app dup dup))) := by
  have i : Typable 2 ident := ⟨[],_,by simp [Clean],identityType 2⟩
  have v : Typable 1 (.var 4) := normalOne (k := 5) (.head (.var (by decide)))
  refine ⟨(separate (by decide)).mpr i,fun h => ?_,
    share (by decide) (monotone (by decide) i),
    (separate (by decide)).mpr (monotone (by decide) v),?_⟩
  · exact Nat.not_succ_le_self _ (shared.mp h).1
  intro n h
  exact noLoop (n+2) ((separate (by omega)).mp (monotone (by omega) h))

end FrontierResearch.Square
