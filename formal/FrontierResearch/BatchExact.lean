import FrontierResearch.BatchForward

namespace FrontierResearch.Batch
open Ty Job Msg Reply

theorem budget (l : j ≤ blockLimit n) (r : k ≤ blockLimit n) : j+k ≤ 2^n := by
  cases n with
  | zero => simp [blockLimit] at *; omega
  | succ m =>
    simp only [blockLimit] at l r
    rw [Nat.pow_succ]
    omega

theorem launch (c : Scoped v) (h : Prepared n v (run e t x))
    (p : Plans n v q) (s0 : Valid v s) (ih : Shorter n (run e t x :: q)) :
    Execute n (run e t x :: q) s := by
  obtain ⟨g,_,d⟩ := h
  have ce := cleanMap (e := e) c
  obtain ⟨a,r,j,k,b,o,z,l,u⟩ := boundedBlock d ce g
  have len := budget l u
  have tr := b.reduced.trim g
  cases b with
  | @var _ i a look =>
    rw [List.getElem?_map] at look
    cases hit : e[i]? with
    | none => simp [hit] at look
    | some y =>
      rw [hit,Option.map_some] at look
      obtain rfl := Option.some.inj look
      apply Execute.var hit
      refine ih v _ _ c ?_ s0 ?_
      · exact plansCons.mpr ⟨⟨tr,r,j,k,o,z,len⟩,p⟩
      · simp only [loadCons,loadJob,loadTerm]; omega
  | @lam a _ t b _ ca ta body =>
    have cb := body.forget.closed (List.forall_mem_cons.mpr ⟨ca,ce⟩)
    have cc : Closed (.arr a b) := ⟨ca,cb⟩
    have cg : TrimEnv n (a :: e.map v) := List.forall_mem_cons.mpr ⟨ta,g⟩
    apply Execute.lambda
    apply ih _ _ _ (c.moreNames ca cb cc ca)
    · simp only [plansCons,Prepared,List.map_cons,envMore,moreUp,plansPush]
      exact ⟨⟨cg,_,body⟩,⟨tr,r,j,k,o,z,len⟩,p⟩
    · exact validCons.mpr ⟨rfl,validLift.mpr s0⟩
    · simp only [loadCons,loadJob,loadTerm,push,loadMove]; omega
  | @app _ f a b _ u _ fn arg =>
    have cc := fn.forget.closed ce
    by_cases isLam : ∃ t, f = .lam t
    · obtain ⟨t,rfl⟩ := isLam
      obtain ⟨_,_,_,_,core,i,m,_⟩ := fn.decompose
      cases core with
      | lam ca ta body =>
        cases i
        cases m
        have cg : TrimEnv n (a :: e.map v) := List.forall_mem_cons.mpr ⟨ta,g⟩
        apply Execute.beta
        apply ih _ _ _ (c.moreNames cc.1 cc.2 cc cc)
        · simp only [plansCons,Prepared,List.map_cons,envMore,moreUp,plansPush]
          exact ⟨⟨g,_,arg⟩,⟨cg,_,body⟩,⟨tr,r,j,k,o,z,len⟩,p⟩
        · exact validLift.mpr s0
        · simp only [loadCons,loadJob,loadTerm,push,loadMove]; omega
    · have openHead : HeadOpen f := by
        cases f with
        | lam b => exact (isLam ⟨b,rfl⟩).elim
        | _ => trivial
      apply Execute.callFn openHead
      apply ih _ _ _ (c.moreNames cc.1 cc.2 cc cc)
      · simp only [plansCons,Prepared,envMore,moreUp,plansPush]
        exact ⟨⟨g,_,fn⟩,⟨g,_,arg⟩,⟨tr,r,j,k,o,z,len⟩,p⟩
      · exact validCons.mpr ⟨rfl,validLift.mpr s0⟩
      · simp only [loadCons,loadJob,loadTerm,push,loadMove]; omega

theorem executePlan (c : Scoped v) (p : Plans n v q) (s0 : Valid v s) : Execute n q s := by
  suffices ∀ d w t b, Scoped w → Plans n w t → Valid w b → load n t = d → Execute n t b from
    this _ _ _ _ c p s0 rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro w t b cv j h rfl
    have r : Shorter n t := fun _ _ _ a l k le => ih _ le _ _ _ a l k rfl
    cases t with
    | nil => exact .finish (complete cv h)
    | cons m q =>
      obtain ⟨f,g⟩ := plansCons.mp j
      cases m with
      | run => exact launch cv f g h r
      | forward => exact resume cv f g h r

theorem start (d : Reduced n Γ t a flag) (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ) :
    Accept n t := by
  let v (i : Nat) := Γ[i]?.getD a
  have cv : Scoped v := by
    intro i
    unfold v
    cases l : Γ[i]? with
    | none => exact d.forget.closed c
    | some b => exact c b (List.mem_of_getElem? l)
  have e : (List.range Γ.length).map v = Γ := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [v,List.getElem?_eq_getElem hi]
  refine ⟨Γ.length,executePlan cv ?_ (by simp [Valid])⟩
  rw [plansCons,Prepared,e]
  exact ⟨⟨g,_,by simpa [v] using d⟩,by simp [Plans]⟩

theorem acceptOfTyping (h : Typable n t) : Accept n t := by
  obtain ⟨Γ,a,c,d⟩ := h
  obtain ⟨_,r⟩ := normalize d c
  apply start r (pruneClean c)
  intro b e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
  exact pruned _

/-- Existential termination of the joint replay machine. The only
bound on the frontend is the per-forwarding budget 2^n. -/
theorem exactRun (n : Nat) (t : Term) : Accept n t ↔ Typable n t :=
  ⟨Accept.sound,acceptOfTyping⟩

end FrontierResearch.Batch
