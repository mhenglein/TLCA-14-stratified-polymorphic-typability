import FrontierResearch.BatchForward

namespace FrontierResearch.Batch
open Ty Job Msg Reply

theorem planRun (g : TrimEnv n (e.map v)) (d : Reduced n (e.map v) t (v x) flag) :
    Prepared n v (run e t x (blockLimit n)) :=
  ⟨g,leadingBound (d.trim g),_,d⟩

/-- The private key is fixed by the old traffic. Reopen the whole
premise at this key, including under all surviving binders. -/
theorem publishFirst (c : Scoped v) (ce : Clean (.scope 0) (e.map v))
    (g : TrimEnv n (e.map v)) (l : (v x).leading ≤ d)
    (h : Reduced n (e.map v) t (v x) true)
    (p : Plans n v q) (s0 : Valid v s) (fr : ∀ u, (v u).ok (.fresh (newKey s)))
    (ih : Shorter n (run e t x d :: q)) : Execute n (run e t x d :: q) s := by
  generalize ex : v x = X at h
  cases h with
  | @gen i _ _ a flag f _ b =>
    have ca := b.forget.closed ce
    let j := newKey s
    let inner := openAt (.atom j) 0 (a.close i 0)
    have body : Reduced n (e.map v) t inner flag := by
      have z := b.replace (properAtom.put (x := i) (u := .atom j) True.intro True.intro)
      rw [envSingle f] at z
      unfold inner
      rw [betaClose ca]
      exact z
    have ci := body.forget.closed ce
    have no : (a.close i 0).ok (.fresh j) := by
      have k := fr x
      rw [ex] at k
      exact k
    have eq : v x = .all (inner.close j 0) :=
      ex.trans (congrArg Ty.all (closeAfterOpen _ no).symm)
    rw [eq,leading,leadingClose] at l
    obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
    apply Execute.publish
    apply ih _ _ _ (c.moreNames ci ci ci ci)
    · simp only [plansCons,Prepared,envMore,plansPush]
      exact ⟨⟨g,show inner.leading ≤ m by omega,_,body⟩,p⟩
    · simp only [validCons,Holds,read,moreUp,validAppend,protectMore,validLift]
      exact ⟨eq,fun _ m => by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
        exact fr u,s0⟩
    · simp only [loadCons,loadJob,push,loadMove]; omega

theorem launch (c : Scoped v) (h : Prepared n v (run e t x d))
    (p : Plans n v q) (s0 : Valid v s) (fr : ∀ u, (v u).ok (.fresh (newKey s)))
    (ih : Shorter n (run e t x d :: q)) : Execute n (run e t x d :: q) s := by
  obtain ⟨g,l,flag,der⟩ := h
  have ce := cleanMap (e := e) c
  cases flag with
  | true => exact publishFirst c ce g l der p s0 fr ih
  | false =>
    obtain ⟨a,r,j,k,b,o,_,z⟩ := der.decompose
    rw [z rfl] at o
    have tr := b.reduced.trim g
    obtain ⟨j,o,le⟩ := o.compress (b.reduced.forget.closed ce) tr
    have len := Nat.le_trans le (leadingBound tr)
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
        · exact plansCons.mpr ⟨⟨tr,j,o,len⟩,p⟩
        · simp only [loadCons,loadJob,loadTerm]; omega
    | @lam a _ t b _ ca ta body =>
      have cb := body.forget.closed (List.forall_mem_cons.mpr ⟨ca,ce⟩)
      have cg : TrimEnv n (a :: e.map v) := List.forall_mem_cons.mpr ⟨ta,g⟩
      generalize ex : v x = X at o
      cases o
      apply Execute.lambda
      apply ih _ _ _ (c.moreNames ca cb ca cb)
      · simp only [plansCons,Prepared,List.map_cons,envMore,plansPush]
        exact ⟨⟨cg,leadingBound (body.trim cg),_,body⟩,p⟩
      · simp only [validCons,Holds,read,moreUp,validLift]
        exact ⟨ex,s0⟩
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
            exact ⟨⟨g,leadingBound (arg.trim g),_,arg⟩,⟨cg,leadingBound (body.trim cg),_,body⟩,
              ⟨tr,j,o,len⟩,p⟩
          · exact validLift.mpr s0
          · simp only [loadCons,loadJob,loadTerm,push,loadMove]; omega
      · have openHead : HeadOpen f := by
          cases f with
          | lam t => exact (isLam ⟨t,rfl⟩).elim
          | _ => trivial
        apply Execute.callFn openHead
        apply ih _ _ _ (c.moreNames cc.1 cc.2 cc cc)
        · simp only [plansCons,Prepared,envMore,moreUp,plansPush]
          exact ⟨⟨g,leadingBound (fn.trim g),_,fn⟩,⟨g,leadingBound (arg.trim g),_,arg⟩,
            ⟨tr,j,o,len⟩,p⟩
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
    let f := free (newKey b) ∘ w
    have cf : Scoped f := fun x => freeClosed (cv x)
    have pf : Plans n f t := fun a e => freePlan (j _ e)
    have hf : Valid f b := fun a e => freeHolds (h _ e) (newBound e)
    have fr : ∀ x, (f x).ok (.fresh (newKey b)) := fun _ => freeFresh _
    cases t with
    | nil => exact .finish (complete cv h)
    | cons m q =>
      obtain ⟨a,g⟩ := plansCons.mp pf
      cases m with
      | run => exact launch cf a g hf fr r
      | forward => exact resume cf a g hf fr r

theorem start (d : Reduced n Γ t a flag) (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (size : slots t = Γ.length) : Accept n t := by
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
  unfold Accept initial
  rw [size]
  apply executePlan cv _ (by simp [Valid])
  rw [plansCons]
  refine ⟨planRun (flag := flag) (by rwa [e]) ?_,by simp [Plans]⟩
  rw [e]
  simpa [v] using d

theorem acceptOfTyping (h : Typable n t) : Accept n t := by
  obtain ⟨Γ,a,c,d⟩ := h
  have cl : Clean (.scope 0) (Γ.take (slots t)) := fun w e => c w (List.mem_of_mem_take e)
  obtain ⟨_,r⟩ := normalize (cutEnv d (Nat.le_refl _)) cl
  apply start r (pruneClean cl)
  · intro b e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    exact pruned _
  · simp [pruneEnv,Nat.min_eq_left (enough d)]

/-- One untyped queue followed by a game against every replay schedule. -/
theorem exactRun (n : Nat) (t : Term) : Accept n t ↔ Typable n t :=
  ⟨Accept.sound,acceptOfTyping⟩

end FrontierResearch.Batch
