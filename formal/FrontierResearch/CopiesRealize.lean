import FrontierResearch.CopiesBuild

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem freeCall (c : ContextOK k Γ o) (e : Γ[i]? = some poly)
    (h : Closed a) : Deriv (k+1) Γ (.app (.var i) (.var o)) a :=
  acceptCall (v := false) (by have := c.high; omega) e (anyType c h) h

theorem buildPair (c : ContextOK k Γ o) (s : Has k Γ i v) (p : Has k Γ j w)
    (h : v = false ∨ w = false) : Pass k Γ (pairCheck k o i j) := by
  apply buildOuter c s
  intro a ca
  have g := ctxNext c (clParam v ca)
  apply buildOuter g (hasNext p _)
  intro b cb
  have d := ctxNext g (clParam w cb)
  have pos : 2 ≤ k+1 := by have := c.high; omega
  rcases h with rfl | rfl
  · exact ⟨_,share pos _ d.clean (freeCall (i := 1) d rfl cb)
      (acceptCall (v := w) pos rfl (anyType d cb) cb)⟩
  · exact ⟨_,share pos _ d.clean
      (acceptCall (v := v) (i := 1) pos rfl (anyType d ca) ca)
      (freeCall d rfl ca)⟩

theorem commonArgs (_c : ContextOK k Γ o) (s : Γ[i]? = some (value v a))
    (p : Γ[j]? = some (value w b)) (h : v = true ∨ w = true)
    (ca : Closed a) (cb : Closed b) :
    ∃ u, Closed u ∧ Deriv (k+1) Γ (.var i) u ∧ Deriv (k+1) Γ (.var j) u := by
  rcases h with rfl | rfl
  · exact ⟨_,clValue w cb,fromLeaf (.var s) (by omega) (clValue w cb),.var p⟩
  · exact ⟨_,clValue v ca,.var s,fromLeaf (.var p) (by omega) (clValue v ca)⟩

theorem buildEither (c : ContextOK k Γ o) (s : Has k Γ i v) (p : Has k Γ j w)
    (h : v = true ∨ w = true) : Pass k Γ (eitherCheck k o i j) := by
  apply buildInner c s
  intro a ca
  have g := ctxNext c (clValue v ca)
  apply buildInner g (hasNext p _)
  intro b cb
  have d := ctxNext g (clValue w cb)
  obtain ⟨_,_,l,r⟩ := commonArgs (i := 1) (j := 0) d rfl rfl h ca cb
  exact ⟨_, share (by have := c.high; omega) k d.clean l r⟩

theorem buildFork (c : ContextOK k Γ o) (s : Has k Γ i u)
    (p : Has k Γ j v) (q : Has k Γ r w) (h : u = false ∨ v = true ∨ w = true) :
    Pass k Γ (forkCheck k o i j r) := by
  apply buildInner c p
  intro a ca
  have g := ctxNext c (clValue v ca)
  apply buildInner g (hasNext q _)
  intro b cb
  have d := ctxNext g (clValue w cb)
  have pos : 2 ≤ k+1 := by have := c.high; omega
  have e := hasNext (hasNext s (value v a)) (value w b)
  rcases h with rfl | yes
  · apply buildTest d e clBottom
    have l := ctxNext d clPoly
    exact ⟨_,keep l.clean
      (acceptCall (i := 0) (v := false) (a := value v a) pos rfl (.var (i := 2) rfl) (clValue v ca))
      (acceptCall (i := 0) (v := false) (a := value w b) pos rfl (.var (i := 1) rfl) (clValue w cb))⟩
  · obtain ⟨t,ct,x,y⟩ := commonArgs (i := 1) (j := 0) d rfl rfl yes ca cb
    apply buildTest d e ct
    have l := ctxNext d (clParam u ct)
    exact ⟨_,keep l.clean
      (acceptCall (i := 0) (v := u) pos rfl (x.shift d.clean) ct)
      (acceptCall (i := 0) (v := u) pos rfl (y.shift d.clean) ct)⟩

theorem realizeClause (c : ContextOK k Γ m) (v : Fin m → Bool)
    (s : ∀ i, Has k Γ i.val (v i)) (j : Clause (Fin m)) (h : Holds v j) :
    Pass k Γ (emit k j) := by
  cases j with
  | exclude a b => exact buildPair c (s a) (s b) h
  | require a b => exact buildEither c (s a) (s b) h
  | branch a b r => exact buildFork c (s a) (s b) (s r) h

end FrontierResearch.Copies
