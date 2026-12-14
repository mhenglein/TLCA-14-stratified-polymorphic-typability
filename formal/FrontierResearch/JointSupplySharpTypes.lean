import FrontierResearch.JointSupplySharpReject

namespace FrontierResearch.JointSupply.Sharp
open Term Ty Shell

def tail (d : Nat) (w : Ty) := arrows w (d+4) w
def extraTy (d : Nat) (w : Ty) := Ty.arr w (tail d w)
def base (d : Nat) (w : Ty) := arrows w (d+3) (extraTy d w)
def domain (d : Nat) (w a : Ty) := arrows w d (.arr (.arr a (tail d w)) (base d w))
def supplier (d : Nat) (w a : Ty) := Ty.arr (domain d w a) (domain d w a)
def general (d x : Nat) (w : Ty) := Ty.all ((supplier d w (.atom x)).close x 0)

def values (d : Nat) (i : Nat) :=
  let w := selector (d+3)
  match i with
  | 0 => Ty.arr (extraTy d w) (base d w)
  | 1 => extraTy d w
  | 2 => w
  | _ => Ty.arr (.arr w w) (tail d w)

theorem typeSeeds (d i : Nat) (l : i < 4) :
    Deriv n [] (first (seeds d i)) (values d i) := by
  have c := selectorClosed (d+3)
  match i with
  | 0 => exact typeFirst _ _ c (b := extraTy d _) ⟨c,arrowsClosed _ c c⟩
  | 1 => exact typeFirst _ _ c c
  | 2 => exact projectionType _ _
  | 3 =>
    unfold values tail
    dsimp only
    rw [arrowsLast]
    exact typeFirst _ _ c (b := .arr _ _) ⟨c,c⟩
  | i+4 => omega

theorem arrowsFresh (d) (w : y.ok (.fresh x)) (z : b.ok (.fresh x)) :
    (arrows y d b).ok (.fresh x) := by
  induction d with
  | zero => exact z
  | succ _ ih => exact ⟨w,ih⟩

theorem domainClosed (d) (c : Closed w) (z : Closed a) : Closed (domain d w a) :=
  arrowsClosed d c (b := .arr _ _)
    ⟨⟨z,arrowsClosed (d+4) c c⟩,arrowsClosed (d+3) c (b := .arr _ _) ⟨c,arrowsClosed _ c c⟩⟩

theorem prefixOpen (d x) (u : Ty) (c : Closed w) (f : w.ok (.fresh x))
    (o : openAt u 0 (b.close x 0) = a) (e : depth x b = 3) :
    openAt u 0 ((arrows w d b).close x 0) = arrows w d a ∧
    depth x (arrows w d b) = d+3 := by
  induction d with
  | zero => exact ⟨o,e⟩
  | succ d ih =>
    rw [Shell.arrows,Ty.close,noClose f,Ty.openAt,(unchanged c).1,ih.1,depth,
      depthFresh f,ih.2]
    simp [Shell.arrows,forkCost]

theorem instantiate (d x) (c : Closed w) (f : w.ok (.fresh x)) (z : Closed a)
    (v : Deriv (d+4) Γ t (general d x w)) :
    Deriv (d+4) Γ t (supplier d w a) := by
  have cr : Closed (tail d w) := arrowsClosed _ c c
  have fr : (tail d w).ok (.fresh x) := arrowsFresh _ f f
  have cb : Closed (base d w) := arrowsClosed _ c (b := extraTy d w) ⟨c,cr⟩
  have fb : (base d w).ok (.fresh x) := arrowsFresh _ f (b := extraTy d w) ⟨f,fr⟩
  have u : openAt a 0 ((domain d w (.atom x)).close x 0) = domain d w a ∧
      depth x (domain d w (.atom x)) = d+3 := by
    apply prefixOpen d x a c f
    · simp only [Ty.close,noClose fr,noClose fb,Ty.openAt,if_true,(unchanged cr).1,
        (unchanged cb).1]
    · simp only [depth,depthFresh fr,depthFresh fb,if_true]
      rfl
  have cd := domainClosed d c (a := .atom x) True.intro
  have cs : Closed (supplier d w (.atom x)) := ⟨cd,cd⟩
  have cost : ((supplier d w (.atom x)).close x 0).level 0 ≤ d+4 := by
    rw [levelClose cs,supplier,depth,u.2]
    simp [forkCost]
  simpa only [supplier,Ty.close,Ty.openAt,u.1] using Deriv.inst v cost z

end FrontierResearch.JointSupply.Sharp
