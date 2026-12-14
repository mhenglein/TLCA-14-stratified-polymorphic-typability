import FrontierResearch.MixedLockField

namespace FrontierResearch.MixedLock
open Term Ty Span Shell

/-- The selected domain has no shallow free atoms. Once long,
its length determines the arity of the delayed projection. -/
def Protected (n d k : Nat) (b : Ty) :=
  (∀ x, depth x (field d b) ≠ 0 → n < depth x b) ∧
  (n ≤ (field d b).rightLen → b.rightLen = (field d b).rightLen + (k+1) + d)

theorem bind (f : b.ok (.fresh y)) (z : Protected n d k (openAt (.atom y) 0 b)) :
    Protected n d k (.all b) := by
  let a := openAt (.atom y) 0 b
  have e : a.close y 0 = b := Batch.closeAfterOpen _ f
  rw [← e]
  simp only [Protected,field,depth,rightLen,closes,lenClose]
  refine ⟨fun x hx => ?_,z.2⟩
  by_cases h : x=y
  · subst x
    exact (hx (ownClose _)).elim
  · rw [depthClose _ h] at hx ⊢
    exact z.1 _ hx

theorem inversion (l : n ≤ k+1) (t : Trim n b)
    (v : Deriv n [] (hold d (first k)) b) : Protected n d k b := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨_,z⟩ := Overlap.stable c (by simp [TrimEnv]) t v
  have g := Tail.arityLE z
  rw [TailDemand.arityHeld] at g
  cases b with
  | atom | ref => simp [rightLen] at g
  | all b =>
    obtain ⟨y,f⟩ := pickFresh [b]
    have fresh := f b List.mem_cons_self
    have ca : Closed (.atom y) := True.intro
    have tr : Trim n (.atom y) := True.intro
    apply bind fresh
    exact inversion l (t.2.openAt ca tr) (.inst v t.1.2 ca)
  | arr a b =>
    cases d with
    | zero =>
      rw [hold] at v
      refine ⟨fun x u => Nat.lt_of_le_of_lt l ((firstLocked v c l).1 x u), fun p => ?_⟩
      have q := exposedFirst (.refl _) c v p
      simp [field,rightLen,q,Nat.add_assoc]
    | succ d =>
      rw [hold,Term.discard] at z
      obtain ⟨_,w⟩ := Relay.bodyAt z
      obtain ⟨f,h⟩ := inversion l t.2 (Overlap.remove w).forget
      rw [Protected,field,rightLen]
      refine ⟨fun x hx => ?_,fun p => ?_⟩
      · have := f x hx
        rw [depth]
        unfold forkCost
        split <;> omega
      · have := h p
        omega
termination_by (d,b.leading)
decreasing_by
  all_goals subst_vars
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · have z := Ty.leadingClose (x:=y) (d:=0) (openAt (.atom y) 0 b)
    rw [Batch.closeAfterOpen _ fresh] at z
    apply Prod.Lex.right
    rw [← z,leading]
    exact Nat.lt_succ_self _

end FrontierResearch.MixedLock
