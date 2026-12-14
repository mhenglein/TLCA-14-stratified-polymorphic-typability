import FrontierResearch.ManyCallsBuild

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

/-- After contracting, the selector in the active call may be typed
independently of every passive call. No opening is needed here. -/
theorem activeAt (m k n : Nat) : Deriv n [] (active m k (first k)) answer := by
  let a := fun _ : Nat => selector k
  have cp := selectorClosed k
  have v : Deriv n [] (table m []) (arrow m a answer) :=
    abstractAll (fun _ _ => cp) (.lam Nat.zero_lt_one (.var rfl))
  have h := padElim k (.app (padFirst k (v.closed (by simp [Clean]))) v)
  exact supply h (fun _ _ => projectionType k n)

def replace (k : Nat) := liftTerms (single (first k))

theorem repl (k : Nat) : replace k 1 = first k := by
  change (first k).shift = first k
  exact firstRen _ _

theorem activeSub (m k : Nat) :
    (active m k (.var 1)).subst (replace k) = active m k (first k) := by
  unfold active
  rw [giveMap (fun t => t.subst (replace k)) (fun _ _ => rfl)]
  simp only [Function.comp_def,trailSub,subst,repl,
    (tableForm (empty m)).1.keepSub (σ := replace k) (by simp),
    (Silent.firstScoped k).keepSub (σ := replace k) (by simp)]

/-- Pick a type independently for each passive result. The observer
takes those types in order and then consumes the active result. -/
theorem afterRows (k : Nat) (p : Fits m g)
    (each : ∀ e ∈ g, ∃ b, Deriv n [] (entry m e) b) (cr : Closed r) :
    ∃ a, Closed a ∧ Deriv n [a] ((passives m g).subst (replace k)) r := by
  induction g generalizing r with
  | nil => exact ⟨_,cr,.var rfl⟩
  | cons e g ih =>
    obtain ⟨b,d⟩ := each e List.mem_cons_self
    have t : Deriv n [] (.app (first k) (entry m e)) (pad k b) :=
      .app (padFirst k (d.closed (by simp [Clean]))) d
    have c := t.closed (by simp [Clean])
    obtain ⟨a,ca,f⟩ := ih (fun q z => p _ (List.mem_cons_of_mem _ z))
      (fun q z => each _ (List.mem_cons_of_mem _ z)) (r := .arr (pad k b) r) ⟨c,cr⟩
    have v : Scoped 0 (entry m e) := (tableForm (atEdge p List.mem_cons_self)).1
    rw [passives,subst,subst,subst,repl,v.keepSub (by simp)]
    exact ⟨a,ca,.app f (weakenClosed t)⟩

theorem after (p : Fits m g)
    (each : ∀ e ∈ g, ∃ b, Deriv n [] (entry m e) b)
    (s : Beta (test m k g) loc u) : Typable n u := by
  obtain ⟨_,rfl⟩ := (singleRedex k p).2.2 s
  have b : Closed bottom := Nat.zero_lt_one
  obtain ⟨a,c,d⟩ := afterRows k p each (r := .arr answer bottom) ⟨⟨b,b⟩,b⟩
  change Typable n (.lam ((Term.app (passives m g) (active m k (.var 1))).subst (replace k)))
  rw [subst,activeSub]
  exact ⟨[],_,by simp [Clean],.lam c (.app d (weakenClosed (activeAt m k n)))⟩

theorem strict (p : Fits m g) (s : Beta (test m k g) loc u) : Typable 1 u := by
  apply after p _ s
  intro e v
  obtain ⟨c,f⟩ := tableForm (atEdge p v)
  obtain ⟨_,w⟩ := normalShape (normalAt f c)
  exact ⟨_,fromSimple w⟩

theorem simpleEntry (p : Fits m [e]) (ne : e.1 ≠ e.2) :
    ∃ b, Deriv 0 [] (entry m e) b := by
  let a (i : Nat) := if i = e.1 then answer else bottom
  have b : Closed bottom := Nat.zero_lt_one
  have v : Closed answer := ⟨b,b⟩
  have c i : Closed (a i) := by unfold a; split <;> assumption
  obtain ⟨i,j⟩ := p e List.mem_cons_self
  have f : (answer :: env m a [])[e.1+1]? = some answer := by
    change (env m a [])[e.1]? = some answer
    rw [Word.lookup i]; simp [a]
  have u : (answer :: env m a [])[e.2+1]? = some bottom := by
    change (env m a [])[e.2]? = some bottom
    rw [Word.lookup j]; simp [a,Ne.symm ne]
  rcases e with ⟨_,_⟩
  exact ⟨_,abstractAll (fun i _ => c i)
    (.lam v (.app (a := bottom) (.var rfl) (.app (.var f) (.var u))))⟩

theorem strictZero (p : Fits m g) (ne : ∀ e ∈ g, e.1 ≠ e.2)
    (s : Beta (test m k g) loc u) : Typable 0 u :=
  after p (fun _ h => simpleEntry (atEdge p h) (ne _ h)) s

end FrontierResearch.ManyCalls
