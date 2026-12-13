import FrontierResearch.Replace
namespace FrontierResearch
open Ty

/-- The Boolean records whether the last rule was generalization.
An opening must start from a false flag. -/
inductive Reduced (n : Nat) : List Ty → Term → Ty → Bool → Prop where
  | var : Γ[i]? = some a → Reduced n Γ (.var i) a false
  | lam : Closed a → Trim n a → Reduced n (a :: Γ) t b q →
      Reduced n Γ (.lam t) (.arr a b) false
  | app : Reduced n Γ f (.arr a b) p → Reduced n Γ t a q → Reduced n Γ (.app f t) b false
  | gen : Clean (.fresh x) Γ → live n (a.close x 0) →
      Reduced n Γ t a q → Reduced n Γ t (.all (a.close x 0)) true
  | inst : Reduced n Γ t (.all b) false → b.level 0 ≤ n → Closed u → Trim n u →
      Reduced n Γ t (openAt u 0 b) false

theorem Reduced.forget (p : Reduced n Γ t a q) : Deriv n Γ t a := by
  induction p with
  | var e => exact .var e
  | lam c _ _ i => exact .lam c i
  | app _ _ i j => exact .app i j
  | gen f _ _ i => exact .gen f i
  | inst _ k c _ i => exact .inst i k c

/-- Substituting locally closed types creates no introduction-elimination pairs. -/
theorem Reduced.replace (p : Reduced n Γ t a q) (f : Proper n σ) :
    Reduced n (Γ.map (sub σ)) t (a.sub σ) q := by
  induction p generalizing σ with
  | var e => exact .var (by simp [e])
  | lam c h _ i => exact .lam (subScope c f) (subTrim h f) (i f)
  | app _ _ i j => exact .app (i f) (j f)
  | @gen x Γ t a q fresh cost _ i =>
    obtain ⟨y,h⟩ := pickFresh (a.sub σ :: Γ.map (sub σ))
    have ha := h _ List.mem_cons_self
    have hg : Clean (.fresh y) (Γ.map (sub σ)) := fun _ e => h _ (List.mem_cons_of_mem _ e)
    have d := i (f.put (x := x) (u := .atom y) True.intro True.intro)
    rw [envPut fresh] at d
    have z : live n ((a.sub (put σ x (.atom y))).close y 0) := by
      rw [subGen ha, live, subLevel _ f]
      exact cost
    have b := Reduced.gen hg z d
    rw [subGen ha] at b
    exact b
  | inst _ k c m i =>
    rw [subOpen _ f]
    exact .inst (i f) (by rw [subLevel _ f]; exact k) (subScope c f) (subTrim m f)

theorem envSingle (h : Clean (.fresh x) Γ) :
    Γ.map (sub (put atom x u)) = Γ := by
  rw [envPut h]
  simp [show sub atom = id from funext subId]

/-- Cancel an immediate detour by specialization of the whole premise. -/
theorem Reduced.elim (p : Reduced n Γ t (.all b) q) (g : Clean (.scope 0) Γ)
    (cost : b.level 0 ≤ n) (c : Closed u) (m : Trim n u) :
    ∃ r, Reduced n Γ t (openAt u 0 b) r := by
  cases q with
  | false => exact ⟨_,.inst p cost c m⟩
  | true =>
    generalize eq : Ty.all b = v at p
    cases p with
    | @gen x _ _ a q fresh _ h =>
      cases eq
      have e := h.replace (properAtom.put (x := x) c m)
      rw [envSingle fresh] at e
      rw [betaClose (h.forget.closed g)]
      exact ⟨q,e⟩

abbrev pruneEnv (n : Nat) (Γ : List Ty) := Γ.map (prune n some)

theorem pruneClean (c : Clean (.scope 0) Γ) : Clean (.scope 0) (pruneEnv n Γ) := by
  intro a e
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp e
  exact pruneClosed (c t k)

theorem liftSome : liftSlots some = some := by
  funext i
  cases i <;> rfl

theorem pruneIntro (c : Closed a) (f : Clean (.fresh x) Γ)
    (p : Reduced n (pruneEnv n Γ) t (prune n some a) q) :
    ∃ r, Reduced n (pruneEnv n Γ) t (prune n some (.all (a.close x 0))) r := by
  have h : Clean (.fresh (x+1)) (pruneEnv n Γ) := by
    intro v hv
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp hv
    exact pruneFresh (f b e)
  rw [prune]
  split
  · rename_i z
    rw [liftSome, pruneGen a (s := some) (j := 0) rfl]
    refine ⟨true,.gen h ?_ p⟩
    rw [← pruneGen a (s := some) (i := 0) rfl, live, pruneLevel _ (Links.self _)]
    exact z
  · have same : prune n (dropSlot some) a = prune n some a :=
      pruneCongr c (by intro i hi; omega)
    rw [pruneDrop a (s := dropSlot some) (i := 0) rfl, same]
    have d := p.replace (properAtom.put (x := x+1) (u := .atom 0) True.intro True.intro)
    rw [envSingle h] at d
    exact ⟨q,d⟩

theorem pruneElim (g : Clean (.scope 0) Γ) (c : b.ok (.scope 1))
    (p : Reduced n (pruneEnv n Γ) t (prune n some (.all b)) q)
    (cost : b.level 0 ≤ n) (uok : Closed u) :
    ∃ r, Reduced n (pruneEnv n Γ) t (prune n some (openAt u 0 b)) r := by
  rw [prune] at p
  split at p
  · rw [liftSome] at p
    rw [pruneOpen b (Links.self _) uok]
    exact p.elim (pruneClean g) (by rw [pruneLevel _ (Links.self _)]; exact cost)
      (pruneClosed uok) (pruned u)
  · rename_i e
    have z : b.level 0 = 0 := by simp [live,cost] at e; omega
    have h : Closed b := zero c z
    rw [noHit b 0 z, pruneCongr (s := some) (r := dropSlot some) h (by intro i hi; omega)]
    exact ⟨q,p⟩

theorem normalize (h : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    ∃ q, Reduced n (pruneEnv n Γ) t (prune n some a) q := by
  induction h with
  | var e => exact ⟨false,.var (by simp [pruneEnv,e])⟩
  | lam cl _ i =>
    obtain ⟨q,d⟩ := i (by simp [Clean, cl]; exact c)
    exact ⟨_,.lam (pruneClosed cl) (pruned _) d⟩
  | app _ _ i j =>
    obtain ⟨_,l⟩ := i c
    obtain ⟨_,r⟩ := j c
    exact ⟨_,.app l r⟩
  | gen f h i =>
    obtain ⟨_,p⟩ := i c
    exact pruneIntro (h.closed c) f p
  | inst h cost cl i =>
    obtain ⟨_,p⟩ := i c
    exact pruneElim c (h.closed c) p cost cl

end FrontierResearch
