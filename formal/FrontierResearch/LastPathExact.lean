import FrontierResearch.LastPathBound

namespace FrontierResearch.LastPath
open Term Hide Blot Used Width Relay Switch

/-- Failure after one exit at the end of an arbitrary old path. -/
def Fails (n b : Nat) (t : Term) :=
  ∃ s u, Path n b t s ∧ Exit s u ∧ ¬ Typable n u

/-- If the new image contracts at the root, the result still exposes
the original term. In particular the failed exit can be a beta step. -/
theorem contract (j k : Nat) (t : Term) :
    ∃ u, Beta (target j k t) [] u ∧ ∀ n, Typable n u → Typable n t := by
  refine ⟨_,.root,?_⟩
  intro n d
  have inner : Inside t (closeSlots t) := by
    unfold closeSlots
    generalize slots t = m
    induction m with
    | zero => exact .here
    | succ _ ih => exact ih.body
  obtain ⟨_,r⟩ := (Used.deliver j k (payload t) (.var 0)).trans (Padding.payloadRun t)
  rw [subst,subst,Prefix.fillSub,source,subst,trailSub,(payloadForm t).1.keepSub (by simp)] at d
  exact (d.function.steps r).inside inner.arg.body.body

/-- The original rules reach a failing exit precisely when both
numerical tests hold and the hidden term itself fails. -/
theorem exact (pos : 2 ≤ n) (j k b : Nat) (t : Term) :
    Fails n b (program j k t) ↔ j+2 ≤ b ∧ n ≤ k+1 ∧ ¬ Typable n t := by
  constructor
  · rintro ⟨s,u,h,e,f⟩
    have big : j+2 ≤ b := by
      apply Nat.le_of_not_gt
      intro h'
      exact f (Width.safeExit pos (h.widen (by omega)) e)
    have lo : n ≤ k+1 := by
      apply Nat.le_of_not_gt
      intro h'
      exact f (safeExit (by omega) h e)
    exact ⟨big,lo,fun d => f (e.keep pos (h.keep pos ((Used.exactAt pos lo j t).mpr d)))⟩
  · rintro ⟨big,lo,f⟩
    obtain ⟨_,e,g⟩ := contract j k t
    exact ⟨_,_,.copy (j := j+1) .start (by omega) (Used.transfer lo j t),.step e,fun d => f (g n d)⟩

theorem loop (pos : 2 ≤ n) (j k b : Nat) :
    Path n b (program j k (.app dup dup)) (.app dup dup) ↔ j+2 ≤ b ∧ n ≤ k+1 := by
  constructor
  · intro p
    obtain ⟨a,d,_⟩ := (exact pos j k b (.app dup dup)).mp ⟨_,_,p,.step .root,noLoop _⟩
    exact ⟨a,d⟩
  · rintro ⟨a,d⟩
    exact (expose d j _).widen a

/-- Even an unlimited width fails to find the negative instances
at the new boundary. One transfer with one spare lambda suffices. -/
theorem contrast (j k : Nat) (t : Term) :
    (Typable (k+2) (program j k t) ↔ Typable (k+2) t) ∧
    (∀ b, ¬ Fails (k+2) b (program j k t)) ∧
    LastSlot.Step (k+2) (j+1) (program j k t) (target j k t) ∧
    (∃ u, Beta (target j k t) [] u ∧ (Typable (k+2) u ↔ Typable (k+2) t)) := by
  have p : 2 ≤ k+2 := by omega
  have h := LastSlot.exactAt p (Nat.le_refl _) j t
  have a := LastSlot.transfer (Nat.le_refl (k+2)) j t
  obtain ⟨_,e,r⟩ := contract j k t
  refine ⟨h,?_,a,_,e,r _,fun g => (LastSlot.preserve (by omega) a (h.mpr g)).step e⟩
  intro b q
  have := ((exact p j k b t).mp q).2.1
  omega

theorem controls (b : Nat) :
    Typable 2 (program 0 0 (.var 4)) ∧
    ¬ Typable 2 (program 0 0 (.app dup dup)) ∧
    ¬ Path 2 b (program 0 0 (.app dup dup)) (.app dup dup) ∧
    Path 2 2 (program 0 1 (.app dup dup)) (.app dup dup) := by
  have z := LastSlot.zeroHoles 0
  exact ⟨z.1,z.2.1,fun h => (by have := ((loop (by decide) 0 0 b).mp h).2; omega),
    (loop (by decide) 0 1 2).mpr (by decide)⟩

end FrontierResearch.LastPath
