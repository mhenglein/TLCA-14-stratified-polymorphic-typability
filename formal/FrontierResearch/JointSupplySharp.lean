import FrontierResearch.JointSupplyThreshold

namespace FrontierResearch.JointSupply.Sharp
open Term

/-- A counterexample to allowing d delays at order d+4. The slots in
order are X, Z, W, V with the sole longer arity at Z. -/
def seeds (d : Nat) : Nat → Nat
  | 1 => d+4
  | _ => d+3

def walk (t : Term) (i : Nat) : Nat → Term
  | 0 => t
  | d+1 => .app (walk t i d) (.var i)

def body (d : Nat) : Term :=
  .app (.lam (.var 1))
    (.app (.app (.app (walk (.var 0) 3 d) (delay 3 (d+5))) (.var 3)) (.var 3))

def firstCall (d) := Term.app (.var 0) (delay 1 d)

def secondCall (d) :=
  Term.app (walk (.app (.var 1) (delay 3 (d+(d+4)))) 4 d) (.var 5)

def mainTerm (d : Nat) : Term :=
  .app (.lam (.app (.lam (secondCall d)) (firstCall d))) (.lam (body d))

def extra := Term.app (.var 1) (.var 2)
def terms (d) := [mainTerm d,extra]

def route (t : Expr m) (i : Fin m) : Nat → Expr m
  | 0 => t
  | d+1 => .join (route t i d) (.slot i)

def inside (d : Nat) : Expr 5 :=
  .bind (.join (.join (.join (route (.slot 0) 3 d) (waitAt 3 (d+5)))
    (.slot 3)) (.slot 3)) (.slot 1)

def mainGraph (d : Nat) : Expr 4 :=
  .bind (waitAt 0 d) (.bind (inside d)
    (.bind (.check 1 0 (waitAt 2 d))
      (.join (route (.check 2 1 (waitAt 4 (d+(d+4)))) 5 d) (.slot 6))))

def graphs (d : Nat) : List (Expr 4) := [mainGraph d,.join (.slot 1) (.slot 2)]

theorem walkRen (ρ : Nat → Nat) (t i d) :
    (walk t i d).ren ρ = walk (t.ren ρ) (ρ i) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [walk,ren,ih,walk,ren]

theorem compileWalk {s : Modes m} (h : Compile p s t e) {i : Fin m}
    (z : s i = .value) (d) : Compile p s (walk t i.val d) (route e i d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact .join ih (.slot z)

theorem path (d : Nat) {i w : Fin m} : Origin (route (.slot i) w d) i d := by
  induction d with
  | zero => exact .slot
  | succ _ ih => exact .join ih

theorem acts (d) : Acts 0 (d+3) (inside d) :=
  .arg (.here (.join (.join (.join (path d)))) (Nat.le_refl _))

theorem compileInside (p d) : Compile p (extend (plain 4) .value) (body d) (inside d) := by
  rw [extendPlain]
  have h (i : Fin 5) : (plain 5) i = .value := rfl
  apply Compile.bind
  · exact .join (.join (.join (compileWalk (.slot (h 0)) (h 3) d)
      (compileWait (h 3) _)) (.slot (h 3))) (.slot (h 3))
  · rw [extendPlain]
    exact .slot (s := plain 6) (i := 1) rfl

/-- The proposed comparisons really are produced at order d+3.
The parameter path is already long enough for d+4. -/
theorem candidate (d) : Compiled (d+1) 4 (terms d) (graphs d) := by
  apply Compiled.cons
  · apply Compile.shared (a := delay 0 d)
    · exact compileWait (i := 0) rfl d
    · exact delayedName (by omega) _
    · exact compileInside ..
    · exact .arg (.here (.join (.join (.join (path d)))) (by omega))
    · rw [shift,Switch.delayMap 0 1 d _ rfl]
      exact .arg .here
    · simp only [firstCall,secondCall,shift,ren,walkRen,
        Switch.delayMap 3 4 (d+(d+4)) (liftIndex Nat.succ) rfl,
        Switch.delayMap 1 2 d Nat.succ rfl]
      apply Compile.bind
      · apply Compile.use (s := double (plain 4)) (i := 1) (j := 0) rfl
        · exact compileWait (i := 2) rfl d
        · exact delayedName (by omega) _
      · let h := extend (double (plain 4)) .value
        apply Compile.join _ (.slot (s := h) (i := 6) rfl)
        apply compileWalk (i := 5) _ (by rfl)
        apply Compile.use (s := h) (i := 2) (j := 1) rfl
        · exact compileWait (i := 4) rfl _
        · exact delayedName (by omega) _
  · exact .cons (.join (.slot (s := plain 4) (i := 1) rfl)
      (.slot (s := plain 4) (i := 2) rfl)) .nil

end FrontierResearch.JointSupply.Sharp
