import FrontierResearch.LinearHead

namespace FrontierResearch.Buried
open Ty Term

/-- f is the only free variable. The x selected by the outer redex
has index 1 inside the abstraction over a. -/
def inner := Term.lam (.app (.var 2) (.app (.var 1) (.var 0)))
def body := Term.app dup inner
def before (k : Nat) := Term.app (.lam body) (first k)
def after (k : Nat) := Term.app dup (.lam (.app (.var 1) (.app (first k) (.var 0))))

def uses (i : Nat) : Term → Nat
  | .var j => if i = j then 1 else 0
  | .app f u => uses i f + uses i u
  | .lam t => uses (i+1) t

theorem oneStep (k : Nat) : uses 0 body = 1 ∧ Beta (before k) [] (after k) := by
  have e : body.subst (single (first k)) = after k := by
    change Term.app dup (.lam (.app (.var 1) (.app (first k).shift (.var 0)))) = _
    rw [shift,firstRen]
    rfl
  exact ⟨rfl, e ▸ Beta.root⟩

/-- If the first domain of x cannot change, the first domain of
λa.f (x a) cannot change either. Every atom it needs is in the context. -/
theorem inherits (h : Deriv n Γ inner b) (c : Clean (.scope 0) Γ)
    (e : Γ[0]? = some v) (p : Locked n v) :
    Locked n b ∧ ∀ y, Clean (.fresh y) Γ → b.face.depth y = 0 := by
  generalize eq : inner = t at h
  induction h with
  | var | app => cases eq
  | @lam a Γ _ _ cl d =>
    unfold inner at eq
    cases eq
    obtain ⟨_,_,_,arg⟩ := appParts d
    obtain ⟨_,_,f,w⟩ := appParts arg
    have g : Clean (.scope 0) (a :: Γ) := by simp [Clean,cl]; exact c
    have z := (lockedUse f g (i := 1) e p).2.2.2
    refine ⟨True.intro,?_⟩
    intro y fresh
    by_cases q : depth y a = 0
    · exact q
    have v := (Delay.now (i := 0)).carries w rfl q
    exact (Nat.ne_of_gt v (depthFresh (z y (fresh _ (List.mem_of_getElem? e))))).elim
  | @gen x Γ t b fresh sub ih =>
    obtain ⟨l,r⟩ := ih c e eq
    refine ⟨⟨(lockedClose b).mpr l,fun _ => ?_⟩,?_⟩
    · rw [faceClose,levelClose (faceOk (sub.closed c))]
      exact r x fresh
    intro y hy
    change depth y (b.close x 0).face = 0
    rw [faceClose]
    by_cases u : y = x
    · subst y; exact ownClose _
    · rw [depthClose _ u]; exact r y hy
  | @inst _ _ b u _ le cl ih =>
    obtain ⟨l,r⟩ := ih c e eq
    obtain ⟨v,_,w⟩ := miss b (l.2 le) cl l.1
    refine ⟨w,fun y f => ?_⟩
    rw [v]; exact r y f

theorem lower (h : Typable n (before k)) : k+2 ≤ n := by
  by_cases lo : k+2 ≤ n
  · exact lo
  exfalso
  obtain ⟨Γ,_,c,d⟩ := h
  obtain ⟨_,_,f,x⟩ := appParts d
  obtain ⟨_,r⟩ := normalize f c
  obtain ⟨_,a⟩ := normalize x c
  obtain ⟨_,_,_,_,b,o,g,_⟩ := r.decompose
  cases b with
  | lam cl _ v =>
    cases o
    rw [prune] at g
    cases g
    have q := (firstLocked a.forget (pruneClean c) (by omega)).2
    obtain ⟨_,_,l,u⟩ := appParts v.forget
    have z := pruneClean (n := n) c
    have clean := (show ∀ w, Closed w → Clean (.scope 0) (w :: pruneEnv n Γ) from
      fun _ closed w hw => by
        rcases List.mem_cons.mp hw with rfl | m
        · exact closed
        · exact z w m) _ cl
    exact SelfCall.here.demands l clean (inherits u clean rfl q).1

theorem ownFresh (a : Ty) (x d : Nat) : (a.close x d).ok (.fresh x) := by
  induction a generalizing d with
  | atom i => by_cases e : x = i <;> simp [close,ok,Guard.refOK,Guard.atomOK,e]
  | ref => trivial
  | arr _ _ l r => exact ⟨l d,r d⟩
  | all _ ih => exact ih (d+1)

theorem share (h : Deriv n (.atom 0 :: Γ) t bottom)
    (f : Clean (.fresh 0) Γ) (le : 2 ≤ n) : Deriv n Γ (.app dup (.lam t)) bottom := by
  have a : Deriv n Γ (.lam t) (waitFor 1 bottom) :=
    .gen (x := 0) f (.lam (a := .atom 0) True.intro h)
  have c := waitClosed 1 (b := bottom) Nat.zero_lt_one
  have u : Deriv n (waitFor 1 bottom :: Γ) (.var 0) (waitFor 1 bottom) := .var rfl
  exact .app (.lam c (.app (skipCall (r := 0) u le Nat.zero_lt_one c) u)) a

theorem beforeOrder (k n : Nat) : Typable n (before k) ↔ k+2 ≤ n := by
  refine ⟨lower,fun le => ?_⟩
  have p : 1 ≤ n := by omega
  have c : Clean (.scope 0) [] := by simp [Clean]
  have u : Deriv n [bottom] (first k) (selector k) :=
    (projectionType k n).free c p (Nat.zero_le 1)
  refine ⟨[bottom],bottom,leavesClean 1,.app (.lam (selectorClosed k) ?_) u⟩
  have f : Clean (.fresh 0) [selector k,bottom] := by
    intro a h
    simp only [List.mem_cons,List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ownFresh _ _ _
    · trivial
  have d : Deriv n [.atom 0,selector k,bottom] (.var 1) (selector k) := .var rfl
  have a := startCall d le (a := .atom 0) True.intro
  have b := waitClosed k (b := .atom 0) True.intro
  apply share _ f (by omega)
  exact .app (fromLeaf (.var (i := 2) rfl) p ⟨b,Nat.zero_lt_one⟩) (.app a (.var rfl))

theorem afterOrder (k n : Nat) : Typable n (after k) ↔ 2 ≤ n := by
  refine ⟨dupLamLower,fun le => ?_⟩
  have i : Deriv n [.atom 0,.atom 0,bottom] (delay 0 k) (waitFor k (.atom 0)) := by
    apply delayType k 0 rfl
    intro y lt a h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact Nat.ne_of_gt lt
    · exact Nat.ne_of_gt lt
    · trivial
  have h := Deriv.lam (a := .atom 0) True.intro i
  have b := waitClosed k (b := .atom 0) True.intro
  have f : Clean (.fresh 0) [bottom] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    trivial
  refine ⟨[bottom],bottom,leavesClean 1,share ?_ f le⟩
  exact .app (fromLeaf (.var (i := 1) rfl) (by omega) ⟨b,Nat.zero_lt_one⟩) (.app h (.var rfl))

/-- Binding the only free variable f leaves the thresholds unchanged.
The selected contraction then takes place under the new lambda. -/
theorem closedGap (k n : Nat) :
    uses 0 body = 1 ∧ Beta (.lam (before k)) [.body] (.lam (after k)) ∧
      (Typable n (.lam (before k)) ↔ k+2 ≤ n) ∧
      (Typable n (.lam (after k)) ↔ 2 ≤ n) := by
  refine ⟨(oneStep k).1,.body (oneStep k).2,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun h => (beforeOrder k n).mp h.body
  · intro le
    exact (abstractBody (by omega)).mpr ((beforeOrder k n).mpr le)
  · exact fun h => (afterOrder k n).mp h.body
  · intro le
    exact (abstractBody (by omega)).mpr ((afterOrder k n).mpr le)

theorem arbitraryDrop (n : Nat) (p : 2 ≤ n) :
    ∃ b u z, uses 0 b = 1 ∧ Beta (.app (.lam b) u) [] z ∧
      ¬ Typable n (.app (.lam b) u) ∧ Typable 2 z := by
  exact ⟨body,first (n-1),after (n-1),(oneStep (n-1)).1,(oneStep (n-1)).2,
    fun h => by have := lower h; omega, (afterOrder _ _).mpr (Nat.le_refl _)⟩

end FrontierResearch.Buried
