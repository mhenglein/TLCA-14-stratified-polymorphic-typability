import FrontierResearch.TailDemandSeries

namespace FrontierResearch.TailDemand
open Term Ty Shell Span Overlap

/-- A concrete reading of the required positions. We can put an
actual projection behind d unused lambdas at exactly this type. -/
def witness (n k : Nat) (a : Ty) : Series :=
  ⟨a.rightLen,fun d => Deriv n [] (hold d (first k)) a⟩

theorem arityHeld (d k) : arity (hold d (first k)) = d+(k+1) := by
  induction d with
  | zero => simpa [hold] using Redirect.arityFirst k
  | succ d ih => rw [hold,Term.discard,arity,shift,arityRen,ih]; omega

theorem long (g : k+1 ≤ a.rightLen) : (witness n k a).Long k := by
  refine ⟨g,fun i d => ?_⟩
  change Deriv n [] (hold i (first k)) a at d
  have l := Grow.exposed (.refl _) d (by simp [Clean])
  rwa [arityHeld] at l

theorem clear (p : Reduced n Γ (hold j (first k)) a q) : (witness n k a).hit j := by
  induction Γ generalizing q with
  | nil => exact p.forget
  | cons t Γ ih =>
    have v : Reduced n (t :: Γ) (hold j (first k)).shift a q := by
      rwa [Tree.holdClosed]
    exact ih (remove v)

theorem lift (h : (witness n k a).hit d) (Γ : List Ty) :
    Deriv n Γ (hold d (first k)) a := by
  change Deriv n [] (hold d (first k)) a at h
  have v := h.move (Δ := Γ) (ρ := id) (by simp [Clean]) (by simp)
  rwa [renId] at v

theorem arrow (c : Closed (.arr a b)) (t : Trim n (.arr a b)) (k) :
    (witness n k (.arr a b)).drop 1 = witness n k b := by
  have e : ∀ d, (witness n k (.arr a b)).hit (1+d) ↔ (witness n k b).hit d := by
    intro d
    rw [Nat.add_comm]
    constructor
    · intro v
      obtain ⟨_,w⟩ := stable (Γ := []) (by simp [Clean]) (by simp [TrimEnv]) t v
      obtain ⟨_,u⟩ := Relay.bodyAt w
      exact clear (remove u)
    · intro v
      exact Deriv.lam c.1 ((lift v []).shift (by simp [Clean]))
  exact congrArg (Series.mk b.rightLen) (funext fun d => propext (e d))

theorem close (c : Closed a) (t : Trim n (.all (a.close x 0))) (k) :
    Link n (witness n k a) (witness n k (.all (a.close x 0))) := by
  refine ⟨(lenClose _).symm,fun _ v => Deriv.gen (by simp [Clean]) v,?_⟩
  intro d _ h
  obtain ⟨_,w⟩ := stable (Γ := []) (by simp [Clean]) (by simp [TrimEnv]) t h
  obtain ⟨_,z⟩ := Uniform.reopen w (by simp [Clean]) c t.1.2
  exact z.forget

theorem opening (c : Closed (.all b)) (t : Trim n (.all b)) (z : n ≤ b.rightLen)
    (cu : Closed u) (tu : Trim n u) (k) :
    Link n (witness n k (.all b)) (witness n k (openAt u 0 b)) := by
  have l := t.1.2
  have e := deepEnd (u := u) b (Nat.le_trans l z)
  refine ⟨e.symm,fun _ h => Deriv.inst h l cu,?_⟩
  intro d g h
  have s := lift h [.all b]
  have cl : Clean (.scope 0) [.all b] := List.forall_mem_cons.mpr ⟨c,by simp⟩
  have tr : TrimEnv n [.all b] := List.forall_mem_cons.mpr ⟨t,by simp⟩
  have len := Grow.exposed (.refl _) s cl
  rw [arityHeld,e] at len
  obtain ⟨_,j⟩ := stable cl tr (t.2.openAt cu tu) s
  have v : Reduced n [.all b] (.var 0) (openAt u 0 b) false :=
    .inst (.var rfl) l cu tu
  have a := recover g (by rw [rightLen]; omega) cl (i := 0) rfl t v j
  obtain ⟨_,r⟩ := stable cl tr t a
  exact clear r

end FrontierResearch.TailDemand
