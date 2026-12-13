import FrontierResearch.ComputedSupplier

namespace FrontierResearch.Computed
open Term Ty Hide Switch

def route (k : Nat) (a : Ty) : Ty := .arr (.arr polyId a) (pad k a)
def scheme (k : Nat) := Ty.all ((route k (.atom 0)).close 0 0)

theorem padOk (k : Nat) (c : Closed a) : Closed (pad k a) := by
  induction k with
  | zero => exact c
  | succ _ ih => exact ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,ih⟩

theorem applyType (k : Nat) (c : Closed a) :
    Deriv n [] (supplier k) (route k a) := by
  have b : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  suffices ∀ Γ i, Γ[i]? = some (.arr polyId a) →
      Deriv n Γ (delayApply i k) (pad k a) from .lam ⟨b,c⟩ (this _ 0 rfl)
  induction k with
  | zero => exact fun _ _ e => .app (.var e) (weakenClosed (identityType n))
  | succ k ih => exact fun _ i e => .lam b (ih _ (i+1) e)

theorem padDepth (k : Nat) (a : Ty) :
    openAt a 0 ((pad k (.atom 0)).close 0 0) = pad k a ∧
      ((pad k (.atom 0)).close 0 0).level 0 = k+1 := by
  induction k with
  | zero => simp [pad,Ty.close,openAt,level]
  | succ k ih =>
    simp [pad,Ty.close,openAt,level,polyId,ih.1,ih.2,forkCost]

theorem specialize (p : Deriv n Γ f (scheme k)) (hk : 1 ≤ k) (le : k+2 ≤ n)
    (c : Closed a) : Deriv n Γ f (route k a) := by
  have h : ((route k (.atom 0)).close 0 0).level 0 ≤ n := by
    simp [route,Ty.close,level,polyId,(padDepth k a).2,forkCost]
    omega
  have e : openAt a 0 ((route k (.atom 0)).close 0 0) = route k a := by
    simp [route,Ty.close,openAt,polyId,(padDepth k a).1]
  rw [← e]
  exact .inst p h c

theorem wrapType (h : Deriv n [] t a) : Deriv n Γ t.discard (.arr polyId a) :=
  weakenClosed (.lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩ (h.shift (by simp [Clean])))

theorem build (pos : 2 ≤ n) (u : Deriv n [] (payload t) a) (s : Deriv n [] (supplier k) b)
    (l : Deriv n [b] (.var 0) (route k port)) (r : Deriv n [b] (.var 0) (route k a)) :
    Typable n (program k t) := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  have w := Deriv.app l (wrapType (dummyType n))
  have v : Deriv n [b] (trail k (.app (.var 0) dummy.discard)) port := by
    suffices ∀ f, Deriv n [b] f (pad k port) → Deriv n [b] (trail k f) port from this _ w
    clear w l r s
    induction k with
    | zero => exact fun _ h => h
    | succ _ ih => exact fun _ h => ih _ (.app h (weakenClosed (identityType n)))
  have first := Deriv.app v (weakenClosed (identityType n))
  have second := Deriv.app r (wrapType u)
  have last := skipCall (r := 0) first pos
    (show Closed answer from ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) (padOk k (u.closed c))
  exact ⟨[],_,c,.app (.lam (s.closed c) (.app last second)) s⟩

theorem freePayload (pos : 1 ≤ n) (t : Term) : ∃ a, Deriv n [] (payload t) a := by
  obtain ⟨_,a,_,d⟩ := monotone pos (payloadForm t).2.2
  exact ⟨a,by simpa using cutEnv d (k := 0) ((scopedIff _).mp (payloadForm t).1)⟩

theorem spectrum (pos : 2 ≤ n) (hk : 1 ≤ k) (t : Term) :
    Typable n (program k t) ↔ Typable n t ∨ k+2 ≤ n := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  constructor
  · intro d
    by_cases le : k+2 ≤ n
    · exact .inr le
    exact .inl (recover (by omega) (by omega) d)
  · rintro (h | le)
    · have u := payloadType pos h
      exact build pos u (applyType k (u.closed c)) (.var rfl) (.var rfl)
    · obtain ⟨_,u⟩ := freePayload (n := n) (by omega) t
      have s : Deriv n [] (supplier k) (scheme k) :=
        .gen (x := 0) (by simp [Clean]) (applyType k (a := .atom 0) True.intro)
      have r : Deriv n [scheme k] (.var 0) (scheme k) := .var rfl
      exact build pos u s (specialize r hk le ((dummyType n).closed c)) (specialize r hk le (u.closed c))

theorem strict (h : Beta (program k t) p u) : Typable 1 u := by
  obtain ⟨_,b,s,_⟩ := actions k t
  obtain ⟨_,rfl⟩ := (onlyBeta b s).2 h
  have c : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨a,d⟩ := freePayload (Nat.le_refl 1) t
  have r := Deriv.app (applyType k (d.closed c)) (wrapType d)
  have v : Deriv 1 [] dummy (.arr polyId (.arr (pad k a) answer)) :=
    .lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
      (.lam (r.closed c) (.lam Nat.zero_lt_one (.var rfl)))
  have l := padElim k (Deriv.app (applyType k (v.closed c)) (wrapType v))
  have z : Scoped 0 (payload t).discard := (payloadForm t).1.ren (by simp)
  rw [Hide.body,subst,subst,trailSub]
  change Typable 1 (.app (.app (trail k (.app (supplier k) dummy.discard)) ident)
    ((Term.app (.var 0) (payload t).discard).subst (single (supplier k))))
  rw [subst,z.keepSub (by simp)]
  exact ⟨[],_,c,.app (.app l (identityType 1)) r⟩

theorem controls (k : Nat) :
    Typable (k+2) (program (k+1) ident) ∧
    ¬ Typable (k+2) (program (k+1) (.app dup dup)) ∧
    Typable (k+3) (program (k+1) (.app dup dup)) := by
  have i : Typable (k+2) ident := ⟨[],_,by simp [Clean],identityType _⟩
  simp [spectrum (k := k+1) (n := k+2) (by omega) (by omega),
    spectrum (k := k+1) (n := k+3) (by omega) (by omega),i,noLoop]

end FrontierResearch.Computed
