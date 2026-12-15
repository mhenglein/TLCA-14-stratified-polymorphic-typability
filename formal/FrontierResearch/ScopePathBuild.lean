import FrontierResearch.ScopePathPad

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

/-- The two choices of last edge pull different terms out of G P. -/
def moved (s k : Nat) : Dir → Term
  | .fn => maker s k
  | .arg => first s

def slot (s k : Nat) : Dir → Term
  | .fn => .app (.var 0) (first s).shift
  | .arg => .app (maker s k).shift (.var 0)

def word (w : List Dir) (k : Nat) (d : Dir) :=
  w ++ (.arg :: (List.replicate k .fn ++ [d]))

def outside (w : List Dir) (s k : Nat) (d : Dir) (t : Term) :=
  surround w (.app (receiver (countF w) t).shift (trail k (slot s k d)))

def inside (w : List Dir) (s k : Nat) (t : Term) :=
  surround w (.app (receiver (countF w) t) (trail k (.app (maker s k) (first s))))

def pulled (w : List Dir) (s k : Nat) (d : Dir) (t : Term) :=
  Term.app (.lam (outside w s k d t)) (moved s k d)

theorem witnessPath (w : List Dir) (s k : Nat) (d : Dir) (t : Term) :
    Path (moved s k d) (word w k d) (outside w s k d t) (inside w s k t) := by
  apply surroundPath
  apply Path.arg
  apply idsPath
  cases d with
  | fn => exact .fn (v := first s) .hole
  | arg => exact .arg (v := maker s k) .hole

theorem insideYes (pos : 2 ≤ n) (w : List Dir) (s k : Nat) (t : Term) :
    Deriv n [] (inside w s k t) answer :=
  surroundType (k := 0) (a := answer) w clearEnv
    (.app (freeReceiver pos _ _) (innerType pos s k))

theorem pulledYes (pos : 2 ≤ n) (w : List Dir) (s k : Nat) (d : Dir)
    (h : Typable n t) : Deriv n [] (pulled w s k d t) answer := by
  have cl := (dummyType n).closed clearEnv
  have g := makerType pos s k cl
  have p := monoFirst (n := n) s clearEnv cl
  suffices ∃ y, Deriv n [] (moved s k d) y ∧
      Deriv n [y] (slot s k d) (extra k (diag Hide.port)) by
    obtain ⟨y,z,r⟩ := this
    have c := z.closed clearEnv
    exact .app (.lam c (surroundType (k := 0) (a := answer) w
      (List.forall_mem_cons.mpr ⟨c,clearEnv⟩)
      (.app ((fixedReceiver pos _ h).shift clearEnv) (feedIds k r)))) z
  cases d with
  | fn => exact ⟨_,g,.app (.var rfl) (p.shift clearEnv)⟩
  | arg => exact ⟨_,p,.app (g.shift clearEnv) (.var rfl)⟩

theorem pulledIff (pos : 2 ≤ n) (lo : n ≤ s+1) (w : List Dir) (k : Nat) (d : Dir)
    (t : Term) : Typable n (pulled w s k d t) ↔ Typable n t := by
  refine ⟨?_,fun z => ⟨[],_,clearEnv,pulledYes pos w s k d z⟩⟩
  have h : Mark s (moved s k d) (slot s k d) (.app (maker s k).shift (tag s)) := by
    cases d with
    | fn => exact .make
    | arg => exact .arg (v := maker s k) .proj
  exact transferBack pos lo (surroundMark w (.arg (v := receiver (countF w) t)
    (idsMark k h))) (surroundRun w (k := 0)
      ((exposeMarker s k).arg.trans (receive _ _)))

end FrontierResearch.ScopePath
