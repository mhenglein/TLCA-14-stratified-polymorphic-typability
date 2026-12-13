import FrontierResearch.ContactLaunch
import FrontierResearch.Slots
namespace FrontierResearch.Contact
open Ty Fixed Msg Reply Job

theorem loadPerm {q t : List Job} (e : q.Perm t) : load q = load t := by
  induction e with
  | nil => rfl
  | cons _ _ h => rw [loadCons,loadCons,h]
  | swap => simp only [loadCons]; omega
  | trans _ _ l r => exact l.trans r

theorem anyJob (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (g : Plans n v q) (ih : Shorter n q P) : Service n P q s := by
  intro j t e
  have r : Plans n v (j :: t) := fun _ m => g _ (e.mem_iff.mpr m)
  obtain ⟨d,tail⟩ := plansCons.mp (plansClear r (base s))
  cases j with
  | run =>
    obtain ⟨_,w⟩ := d
    apply launch pos (clearProper p (base s)) (clearStrong h (lowerBase s))
      (fun _ => riseAway _ _ _) w tail
    unfold Shorter
    rw [← loadPerm e]
    exact ih

theorem interrupt (pos : 1 ≤ n) (d : Nat) (p : Proper n v)
    (h : Strong n v s) (g : Plans n v q) (r : Shorter n q P)
    (le : cost v s ≤ d) : Round n P d q s := by
  induction d generalizing q s v with
  | zero => exact ⟨anyJob pos p h g r,deadline pos 0 p h le⟩
  | succ d ih =>
    rw [Round]
    refine ⟨anyJob pos p h g r,h.safe p,?_⟩
    intro m t u e c
    obtain ⟨b,map,a,w,eq,cw,hw,lt⟩ := respond pos p h e c
    rw [clearCost] at lt
    rw [costPerm e] at le
    refine ⟨b,map,a,ih cw hw ?_ ?_ (by omega)⟩
    · rw [plansShift,eq]; exact plansClear g _
    · unfold Shorter; rw [loadShift]; exact r

theorem execute (pos : 1 ≤ n) (k : Nat) (p : Proper n v) (h : Strong n v s)
    (g : Plans n v q) (le : load q ≤ k) : Against n k q s := by
  induction k generalizing q v s with
  | zero =>
    refine ⟨?_,complete pos p h⟩
    cases q with
    | nil => rfl
    | cons j t =>
      cases j with
      | run _ u _ => cases u <;> simp only [loadCons,loadJob,nodes] at le <;> omega
  | succ k ih =>
    rw [Against]
    refine ⟨cost v s,interrupt pos _ p h g ?_ (Nat.le_refl _)⟩
    intro w t b cw pt ok lt
    exact ih cw ok pt (by omega)

/-- Both the game and the finite test start with this same valuation. -/
theorem initialPlan (d : Reduced n Γ t a flag) (c : Clean (.scope 0) Γ)
    (g : TrimEnv n Γ) (size : slots t = Γ.length) :
    ∃ v, Proper n v ∧ Plans n v [initial t] := by
  let v (i : Nat) := Γ[i]?.getD a
  have cv : Proper n v := by
    intro i
    unfold v
    cases l : Γ[i]? with
    | none => exact ⟨d.forget.closed c,d.trim g⟩
    | some b =>
      have m := List.mem_of_getElem? l
      exact ⟨c b m,g b m⟩
  have e : (List.range Γ.length).map v = Γ := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [v,List.getElem?_eq_getElem hi]
  refine ⟨v,cv,?_⟩
  rw [initial,size,plansCons,Plan,e]
  exact ⟨⟨flag,by simpa [v] using d⟩,by simp [Plans]⟩

theorem typablePlan (h : Typable n t) : ∃ v, Proper n v ∧ Plans n v [initial t] := by
  obtain ⟨Γ,a,c,d⟩ := h
  have cl : Clean (.scope 0) (Γ.take (slots t)) := fun w e => c w (List.mem_of_mem_take e)
  obtain ⟨_,r⟩ := normalize (cutEnv d (Nat.le_refl _)) cl
  have trim : TrimEnv n (pruneEnv n (Γ.take (slots t))) := by
    intro b e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    exact pruned _
  exact initialPlan r (pruneClean cl) trim (by
    simp [pruneEnv,Nat.min_eq_left (enough d)])

theorem start (pos : 1 ≤ n) (d : Reduced n Γ t a flag) (c : Clean (.scope 0) Γ)
    (g : TrimEnv n Γ) (size : slots t = Γ.length) : Wins n t := by
  obtain ⟨v,p,j⟩ := initialPlan d c g size
  exact execute pos _ p (by simp [Strong]) j (by simp [load,initial,loadJob])

theorem strategy (pos : 1 ≤ n) (h : Typable n t) : Wins n t := by
  obtain ⟨v,p,j⟩ := typablePlan h
  exact execute pos _ p (by simp [Strong]) j (by simp [load,initial,loadJob])

/-- Even one successful execution with only a final safety check suffices. -/
theorem traceExact (pos : 1 ≤ n) (t : Term) : May n t ↔ Typable n t :=
  ⟨May.sound pos,fun h => (strategy pos h).may⟩

theorem gameExact (pos : 1 ≤ n) (t : Term) : Wins n t ↔ Typable n t :=
  ⟨fun h => h.may.sound pos,strategy pos⟩

/-- An untyped scheduling theorem. It does not say that every reply wins. -/
theorem schedule (pos : 1 ≤ n) (t : Term) : May n t ↔ Wins n t :=
  ⟨fun h => strategy pos (h.sound pos),Wins.may⟩

end FrontierResearch.Contact
