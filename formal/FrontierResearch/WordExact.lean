import FrontierResearch.WordMiss

namespace FrontierResearch.Word
open Term Silent Binding Switch

/-- Any distinction made by a closed receiver on same-shape normal inputs
must already be respected by an adequate compatible comparison. -/
theorem separateUse (pos : 2 ≤ n) (c : Compatible R) (d : Determines R n)
    (x : Scoped 0 u) (y : Scoped 0 v) (fx : Final u) (fy : Final v)
    (sh : Silent.Shape u v) (r : R u v) (ch : Scoped 0 f)
    (yes : Typable n (.app f v)) : Typable n (.app f u) := by
  obtain ⟨p,ok,resp⟩ := d
  have q := guardedPair n c ch x y fx fy sh r
  have good := (unguard pos).mpr ((twin n pos).mpr yes)
  have ax := Binding.closed n ch x y
  have ay := Binding.closed n ch y y
  have z := (ok _ ax).mp ((resp _ _ ax ay (q.tests c)).mpr ((ok _ ay).mpr good))
  exact (bothUses (by omega) (Nat.le_succ n) z.argument).1

/-- Necessity on a whole family. For a comparison that determines
membership, every link in every sequence must be recoverable. -/
theorem recover (pos : 2 ≤ n) (c : Compatible R) (obs : Determines R n)
    (x : Valid h d a) (y : Valid h d b) (r : R (word h d a) (word h d b)) :
    ∀ q, q < d → a q = b q := by
  intro i lt
  exact Classical.byContradiction fun ne =>
    hit x lt n (separateUse pos c obs (wordClosed x) (wordClosed y)
      (wordFinal ..) (wordFinal ..) (wordShape ..) r (readClosed lt h (a i))
      (monotone (by omega) (miss y lt (Ne.symm ne))))

/-- The bound is exact on these normal forms. Reflexivity supplies
the comparison in the other direction. -/
theorem onWords (pos : 2 ≤ n) (c : Compatible R) (obs : Determines R n)
    (x : Valid h d a) (y : Valid h d b) :
    R (word h d a) (word h d b) ↔ ∀ q, q < d → a q = b q := by
  refine ⟨recover pos c obs x y,fun e => ?_⟩
  have w : word h d a = word h d b :=
    congrArg (wrap (h+1)) (giveExt d _ fun q lt => congrArg Term.var (e q lt))
  rw [w]
  exact c.same _

/-- The terms carrying a hidden discrepancy have opposite answers
at the chosen order and agree on every contextual computation. -/
theorem gap (k : Nat) (c : Compatible R) (x : Valid h d a) (y : Valid h d b)
    (r : R (word h d a) (word h d b)) (lt : i < d) (ne : a i ≠ b i) :
    Gap R k := by
  let f := readAt h d i (a i)
  have ch := readClosed lt h (a i)
  have u := wordClosed x
  have v := wordClosed y
  have q := guardedPair k c ch u v (wordFinal ..) (wordFinal ..) (wordShape ..) r
  refine ⟨_,_,Binding.closed k ch u v,Binding.closed k ch v v,q,?_⟩
  intro n pos
  have m : Typable n (.app f (word h d b)) := monotone (by omega) (miss y lt (Ne.symm ne))
  refine ⟨⟨?_,?_⟩,(unguard pos).mpr ((twin k pos).mpr m)⟩
  · intro good
    by_cases le : n ≤ k+1
    · exact (hit x lt n (bothUses (by omega) le good.argument).1).elim
    · omega
  · intro le
    have t := normalOne (Hide.normalAt (wordFinal ..) u)
    exact (unguard pos).mpr ((independent le).mpr ⟨monotone (by omega) t,m⟩)

def sequence (f : Fin d → Fin h) (i : Nat) :=
  if e : i < d then (f ⟨i,e⟩).val else 0

theorem valid (f : Fin d → Fin h) : Valid h d (sequence f) := by
  intro i e
  simp [sequence,e]

def showWord (f : Fin d → Fin h) := word h d (sequence f)

theorem injective (pos : 2 ≤ n) (c : Compatible R) (obs : Determines R n)
    (f g : Fin d → Fin h) (r : R (showWord f) (showWord g)) : f = g := by
  funext i
  apply Fin.ext
  simpa [sequence,i.isLt] using recover pos c obs (valid f) (valid g) r i i.isLt

theorem controls :
    ¬ Typable 8 (.app (readAt 2 2 1 0) (word 2 2 (fun _ => 0))) ∧
    Typable 1 (.app (readAt 2 2 1 0) (word 2 2 id)) ∧
    ¬ Typable 2 (.app (readAt 1 1 0 0) (word 1 1 id)) ∧
    word 0 0 a = word 0 0 b := by
  refine ⟨hit (a := fun _ => 0) (fun _ _ => Nat.zero_lt_succ _) (by decide) 8,
    miss (fun i e => e) (by decide) (by decide),hit (a := id) (fun i e => e) (by decide) 2,rfl⟩

end FrontierResearch.Word
