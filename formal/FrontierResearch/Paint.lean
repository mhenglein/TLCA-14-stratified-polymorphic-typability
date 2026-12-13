import FrontierResearch.Colour

namespace FrontierResearch
open Layout Ty Pattern

/-- All free atoms fit below the next lexical marker. -/
def Palette (z : Nat) (σ : Nat → Ty) := ∀ i, ∃ j, j ≤ z ∧ σ i = .atom j

theorem Palette.proper (r : Palette z σ) : Proper n σ := by
  intro x
  obtain ⟨j,_,e⟩ := r x
  rw [e]
  exact ⟨True.intro,True.intro⟩

theorem Palette.fresh (r : Palette z σ) (a : Ty) : (a.sub σ).ok (.fresh (z+1)) := by
  induction a with
  | atom x =>
    obtain ⟨j,le,e⟩ := r x
    rw [sub,e]
    exact Nat.ne_of_gt (Nat.lt_succ_of_le le)
  | ref => trivial
  | arr _ _ l m => exact ⟨l,m⟩
  | all _ p => exact p

theorem Palette.next (r : Palette z σ) : Palette (z+1) (put σ x (.atom (z+1))) := by
  intro i
  unfold put
  split
  · exact ⟨_,Nat.le_refl _,rfl⟩
  · obtain ⟨j,h,e⟩ := r i
    exact ⟨j,Nat.le_succ_of_le h,e⟩

theorem Opens.rename (p : Opens n a b k) (r : Proper n σ) :
    Opens n (a.sub σ) (b.sub σ) k := by
  induction p with
  | nil => exact .nil
  | step cost c t _ i =>
    rw [subOpen _ r] at i
    exact .step (by rw [subLevel _ r]; exact cost) (subScope c r) (subTrim t r) i

theorem Opens.paint (p : Opens n a b k) (c : Closed a) (m : Trim n a) :
    ∃ ps : List Pattern, ps.length = k ∧ (∀ w ∈ ps, w.small n) ∧
      ∀ {X : Type} (f : X → Ty) (v u : X), f v = a → f u = b → (splits v u ps).Real f := by
  induction p with
  | nil =>
    refine ⟨[],rfl,by simp,?_⟩
    intro X f v u l r
    simp [splits,l,r]
  | @step u t b k cost cl tr p i =>
    obtain ⟨ps,len,ok,g⟩ := i (scopeOpen c cl) (m.2.openAt cl tr)
    refine ⟨paths 0 t :: ps,by simp [len],?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | e
      · exact fits m.2 m.1.1 cost
      · exact ok _ e
    · intro X f v x l r
      simp only [splits,realHide,realPair,realTag,realTest,Tag.read,add_some,add_none]
      refine ⟨t,u,openAt u 0 t,l,cl,?_,?_⟩
      · exact splitBuild (a := t) c rfl rfl
      · exact g _ _ _ rfl r

theorem Closes.paint (p : Closes n Γ a b k) (c : Closed a) (m : Trim n a) (r : Palette z σ) :
    ∃ (τ : Nat → Ty) (ps : List Pattern), ps.length = k ∧ Palette (z+k) τ ∧
      Γ.map (sub τ) = Γ.map (sub σ) ∧ (∀ w ∈ ps, w.small n) ∧
      ∀ {X : Type} (f : X → Ty) (E : List X) (v y : X),
        E.map f = Γ.map (sub σ) → f v = a.sub τ → f y = b.sub σ →
        (joins z E v y ps).Real f := by
  induction p generalizing z σ with
  | nil =>
    refine ⟨σ,[],rfl,r,rfl,by simp,?_⟩
    intro X f E v y _ l h
    simp [joins,l,h]
  | @step x t k fr cost q i =>
    let ρ := put σ x (.atom (z+1))
    have hρ : Palette (z+1) ρ := r.next
    have rel : Γ.map (sub ρ) = Γ.map (sub σ) := envPut fr
    obtain ⟨τ,ps,len,range,env,ok,g⟩ := i hρ
    obtain ⟨ct,mt,_⟩ := q.keep c m
    let w := (t.close x 0).sub σ
    have rwit : (t.sub ρ).close (z+1) 0 = w := subGen (r.fresh _)
    have mw : Trim n w := subTrim mt.close r.proper
    have zc : 0 < w.level 0 ∧ w.level 0 ≤ n := by
      unfold w; rw [subLevel _ (r.proper (n := n))]; exact of_decide_eq_true cost
    refine ⟨τ,paths 0 w :: ps,by simp [len],by rwa [Nat.succ_add] at range,
      env.trans rel,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | e
      · exact fits mw zc.1 zc.2
      · exact ok _ e
    · intro X f E v y envf l h
      simp only [joins,realPair,realAll,realHide,realTag,Tag.read,add_some,add_none]
      refine ⟨?_,w,.atom (z+1),t.sub ρ,h,rfl,?_,?_⟩
      · rw [envf]
        intro d hd
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        exact r.fresh j
      · rw [← rwit]
        exact joinBuild (a := t.sub ρ) (subScope ct (hρ.proper (n := n))) rfl rfl rfl
      · apply g
        simp only [List.map_map,Function.comp_def,add_some,envf,rel]
        · exact l
        · rfl

end FrontierResearch
