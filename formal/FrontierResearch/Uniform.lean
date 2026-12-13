import FrontierResearch.Switch

namespace FrontierResearch.Uniform
open Term Ty

/-- Follow only domains, skipping quantifiers. -/
def left : Ty → Nat
  | .all b => left b
  | .arr a _ => left a + 1
  | _ => 0

/-- The last leaf on that path is free atom x. -/
def tip (x : Nat) : Ty → Prop
  | .all b => tip x b
  | .arr a _ => tip x a
  | .atom y => x = y
  | .ref _ => False

theorem leftClose (a : Ty) : left (a.close x d) = left a := by
  induction a generalizing d with
  | atom y => simp only [close]; split <;> rfl
  | ref => rfl
  | arr _ _ i _ => rw [close,left,left,i]
  | all _ i => exact i (d := d+1)

theorem leftOpen (a : Ty) : left a ≤ left (openAt u d a) := by
  induction a generalizing d with
  | atom | ref => exact Nat.zero_le _
  | arr _ _ i _ => exact Nat.succ_le_succ (i (d := d))
  | all _ i => exact i (d := d+1)

theorem leftPut (p : ¬ tip x a) : left (a.sub (put atom x u)) = left a := by
  induction a with
  | atom y => simp [sub,put,show x ≠ y from p]
  | ref => rfl
  | arr _ _ i _ => rw [sub,left,left,i p]
  | all _ i => exact i p

theorem tipOccurs (t : tip x a) : depth x a ≠ 0 := by
  induction a with
  | atom => simp [depth,show _ = _ from t]
  | ref => contradiction
  | arr _ _ l _ =>
    have := l t
    simp only [depth,forkCost]
    split <;> omega
  | all _ h => exact h t

theorem tipFace (t : tip x a) : depth x a.face ≠ 0 := by
  induction a with
  | atom | ref => exact tipOccurs t
  | arr a _ => exact tipOccurs (a := a) t
  | all _ h => exact h t

theorem tipClose (a : Ty) : tip x (a.close y d) ↔ tip x a ∧ x ≠ y := by
  induction a generalizing d with
  | atom z => by_cases h : y = z <;> simp [close,tip,h] <;> grind
  | ref => simp [close,tip]
  | arr _ _ l _ => exact l (d := d)
  | all _ i => exact i (d := d+1)

theorem tipOpen (a : Ty) (h : tip x a) : tip x (openAt u d a) := by
  induction a generalizing d with
  | atom => exact h
  | ref => contradiction
  | arr _ _ l _ => exact l (d := d) h
  | all _ i => exact i (d := d+1) h

theorem tipUse (h : Deriv n Γ (.var i) b) (e : Γ[i]? = some a) (t : tip x a) :
    tip x b := by
  generalize eq : Term.var i = v at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; exact t
  | lam | app => cases eq
  | @gen y Γ _ b fresh _ ih =>
    refine (tipClose b).mpr ⟨ih e eq,?_⟩
    intro he
    subst y
    exact tipOccurs t (depthFresh (fresh a (List.mem_of_getElem? e)))
  | @inst _ _ b _ _ _ _ ih => exact tipOpen b (ih e eq)

theorem reopen (h : Reduced n Γ t (.all (b.close x 0)) q) (c : Clean (.scope 0) Γ)
    (z : Closed b) (le : (b.close x 0).level 0 ≤ n) : ∃ p, Reduced n Γ t b p := by
  obtain ⟨p,h⟩ := h.elim c le (u := .atom x) True.intro True.intro
  have w : put atom x (.atom x) = atom := by
    funext i
    by_cases e : x = i <;> simp [put,e]
  rw [betaClose z,w,subId] at h
  exact ⟨p,h⟩

theorem noOpenLambda (h : Reduced n Γ (.lam t) (.all b) false) : False := by
  obtain ⟨_,_,_,_,s,o,_,e⟩ := h.decompose
  cases s with
  | lam => cases o; cases e rfl

/-- In a common type of I and λy.Pₘ, a free leftmost leaf must also
occur in the result, below the projection's m arrows. -/
theorem deep (i : Reduced n Γ ident a q) (v : Reduced n Γ (.lam (first k)) a p)
    (c : Clean (.scope 0) Γ) (le : n ≤ k+1) (t : tip x a) : k+1 < depth x a := by
  generalize eq : ident = u at i
  induction i generalizing p with
  | var | app => cases eq
  | lam cl _ h =>
    cases eq
    obtain ⟨_,_,_,_,s,o,g,_⟩ := v.decompose
    cases s with
    | lam _ _ d =>
      cases o
      cases g
      have z := tipUse h.forget rfl t
      have r := (firstLocked d.forget (by simp [Clean,cl]; exact c) le).1 x (tipFace z)
      simp only [depth,forkCost]
      split <;> omega
  | @gen y Γ _ a _ _ live d ih =>
    obtain ⟨r,w⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true live).2
    obtain ⟨z,ne⟩ := (tipClose a).mp t
    rw [depth,depthClose _ ne]
    exact ih w c z eq
  | inst s =>
    cases eq
    exact (noOpenLambda s).elim

/-- A permitted opening cannot replace that leaf. -/
theorem oneOpen (i : Reduced n Γ ident (.all b) q)
    (v : Reduced n Γ (.lam (first k)) (.all b) p) (c : Clean (.scope 0) Γ)
    (le : n ≤ k+1) (cost : b.level 0 ≤ n) : left (openAt u 0 b) = left (.all b) := by
  generalize eq : Ty.all b = a at i
  cases i with
  | lam => cases eq
  | @gen x _ _ a _ _ _ h =>
    cases eq
    have cl := h.forget.closed c
    obtain ⟨_,w⟩ := reopen v c cl cost
    have z : ¬ tip x a := by
      intro t
      rw [levelClose cl] at cost
      have d := deep h w c le t
      omega
    rw [betaClose cl,leftPut z,left,leftClose]
  | inst h => exact (noOpenLambda h).elim

theorem stable (steps : Opens n a b j) (i : Reduced n Γ ident a q)
    (v : Reduced n Γ (.lam (first k)) a p) (c : Clean (.scope 0) Γ)
    (le : n ≤ k+1) : left b = left a := by
  induction steps generalizing q p with
  | nil => rfl
  | step cost cl m _ ih =>
    obtain ⟨_,d⟩ := i.elim c cost cl m
    obtain ⟨_,e⟩ := v.elim c cost cl m
    exact (ih d e).trans (oneOpen i v c le cost)

theorem grows (h : Deriv n Γ (.var i) b) (e : Γ[i]? = some a) :
    left a ≤ left b := by
  generalize eq : Term.var i = t at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; exact Nat.le_refl _
  | lam | app => cases eq
  | @gen _ _ _ b _ _ ih => rw [left,leftClose]; exact ih e eq
  | @inst _ _ b u _ _ _ ih => exact Nat.le_trans (ih e eq) (leftOpen b (u := u) (d := 0))

/-- No single input accepted by D can carry both choices at low order. -/
theorem incompatible (f : Reduced n Γ dup (.arr a b) r) (i : Reduced n Γ ident a q)
    (v : Reduced n Γ (.lam (first k)) a p) (c : Clean (.scope 0) Γ) (le : n ≤ k+1) :
    False := by
  obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
  cases core with
  | lam _ _ d =>
    cases o
    cases g
    obtain ⟨_,_,_,_,s,_,_,_⟩ := d.decompose
    cases s with
    | app funUse argUse =>
      have z := grows argUse.forget (a := a) rfl
      obtain ⟨_,_,_,_,u,m,r,_⟩ := funUse.decompose
      cases u with
      | var e =>
        cases r
        have h := Option.some.inj (show some a = _ from e)
        subst_vars
        have h := stable m i v c le
        rw [left] at h
        omega

end FrontierResearch.Uniform
