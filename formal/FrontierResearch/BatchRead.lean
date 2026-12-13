import FrontierResearch.BatchProgram
import FrontierResearch.BatchComplete

namespace FrontierResearch.Batch
open Ty Msg Reply Job

def Interprets (n : Nat) (v : Val) : Job → Prop
  | run e t x _ => Deriv n (e.map v) t (v x)
  | forward x y _ => ∀ Γ t, Deriv n Γ t (v x) → Deriv n Γ t (v y)

def Reads (n : Nat) (v : Val) (q : List Job) := ∀ j ∈ q, Interprets n v j

theorem readMove {q : List Job} : Reads n v (q.map (Job.move f)) ↔ Reads n (v ∘ f) q := by
  have h (j : Job) : Interprets n v (j.move f) ↔ Interprets n (v ∘ f) j := by
    cases j <;> simp [Interprets, Job.move]
  simp [Reads,h]

theorem readCons : Reads n v (j :: q) ↔ Interprets n v j ∧ Reads n v q := by
  simp [Reads]

theorem readProtect {e : List Nat} : Valid v (protect i e) ↔
    Clean (.fresh i) (e.map (v ∘ up)) := by
  simp only [Valid,protect,env,List.forall_mem_map,Holds,Clean,Function.comp_apply]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ⟨freshOfZero,fun h => by rw [depthFresh h]; exact Nat.le_refl _⟩

theorem cleanMap {e : List Nat} (h : Scoped v) : Clean (.scope 0) (e.map v) := by
  simp only [Clean,List.forall_mem_map]
  exact fun x _ => h x

theorem Scoped.pull (h : Scoped v) (f : Nat → Nat) : Scoped (v ∘ f) := fun _ => h _

theorem validAppend {f u : Board} : Valid v (f ++ u) ↔ Valid v f ∧ Valid v u := by
  simp only [Valid,List.forall_mem_append]

def Feasible (n : Nat) (q : List Job) (s : Board) :=
  ∃ v, Scoped v ∧ Reads n v q ∧ Valid v s

theorem Advance.back {P : List Job → Board → Prop} (good : ∀ q s, P q s → Feasible n q s)
    (h : Advance n P q s) : Feasible n q s := by
  cases h with
  | var l ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    rw [readCons] at p
    exact ⟨v,c,readCons.mpr ⟨p.1 _ _ (.var (by simp [l])),p.2⟩,b⟩
  | beta ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    simp only [readCons,Interprets,env,List.map_cons,List.map_map,push,readMove] at p
    obtain ⟨u,t,g,l⟩ := p
    exact ⟨_,c.pull up,readCons.mpr ⟨g _ _ (.app (.lam (c 0) t) u),l⟩,(validMove _ _ _).mp b⟩
  | callFn _ ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    simp only [readCons,Interprets,env,List.map_map,push,readMove] at p
    obtain ⟨f,u,g,l⟩ := p
    obtain ⟨a,t⟩ := validCons.mp b
    rw [show v 2 = .arr (v 0) (v 1) from a] at f
    exact ⟨_,c.pull up,readCons.mpr ⟨g _ _ (.app f u),l⟩,(validMove _ _ _).mp t⟩
  | lambda ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    simp only [readCons,Interprets,env,List.map_cons,List.map_map,push,readMove] at p
    obtain ⟨t,l⟩ := p
    obtain ⟨a,w⟩ := validCons.mp b
    refine ⟨_,c.pull up,readCons.mpr ⟨?_,l⟩,(validMove _ _ _).mp w⟩
    simp only [Holds,read] at a
    rw [Interprets,Function.comp_apply,a]
    exact .lam (c 0) t
  | send ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    rw [readMove] at p
    rw [validMove] at b
    refine ⟨_,c.pull _,readCons.mpr ⟨?_,p⟩,b⟩
    simp [Interprets,link]
  | publish ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    simp only [readCons,Interprets,env,List.map_map,push,readMove] at p
    obtain ⟨g,l⟩ := p
    obtain ⟨a,t⟩ := validCons.mp b
    rw [validAppend,readProtect,liftBoard,validMove] at t
    refine ⟨_,c.pull up,readCons.mpr ⟨?_,l⟩,t.2⟩
    simp only [Holds,read] at a
    rw [Interprets,Function.comp_apply,a]
    exact .gen t.1 g
  | request ih =>
    obtain ⟨v,c,p,b⟩ := good _ _ ih
    simp only [readCons,Interprets,push,readMove] at p
    obtain ⟨g,l⟩ := p
    simp only [validCons,Holds,read,liftBoard,validMove] at b
    obtain ⟨a,t,y,w⟩ := b
    refine ⟨_,c.pull up,readCons.mpr ⟨?_,l⟩,w⟩
    intro Γ z d
    rw [Function.comp_apply,a] at d
    have op := Deriv.inst d (by rw [levelClose (c 0)]; exact t) (c 1)
    rw [betaClose (c 0)] at op
    exact g Γ z (y ▸ op)

theorem Round.board (h : Round n P d q s) : Fits s := by
  induction d generalizing q s with
  | zero => rw [Round] at h; exact h.2.fits
  | succ d ih =>
    rw [Round] at h
    obtain ⟨_,a,b,k⟩ := h
    by_cases busy : ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t
    · obtain ⟨m,t,u,e,l⟩ := busy
      obtain ⟨v,c,p⟩ := (k e l).back (fun _ _ z => ih z)
      exact ⟨v,c,(validPerm e).mpr p⟩
    · exact (resting a b busy).fits

theorem Round.service (h : Round n P d q s) : Service n P q s := by
  cases d <;> rw [Round] at h <;> exact h.1

/-- For the converse the observer selects the first remaining program
job until none is left, then exercises the board. -/
theorem Win.sound (k : Nat) (q : List Job) (s : Board) (h : Win n k q s) : Feasible n q s := by
  induction k generalizing q s with
  | zero =>
    rw [Win] at h
    obtain ⟨rfl,p⟩ := h
    obtain ⟨v,c,b⟩ := p.sound
    exact ⟨v,c,by simp [Reads],b⟩
  | succ k ih =>
    rw [Win] at h
    obtain ⟨_,p⟩ := h
    cases q with
    | nil =>
      obtain ⟨v,c,b⟩ := p.board
      exact ⟨v,c,by simp [Reads],b⟩
    | cons => exact (p.service (.refl _)).back ih

theorem Accept.sound (h : Accept n t) : Typable n t := by
  obtain ⟨v,c,p,_⟩ := Win.sound _ _ _ h
  exact ⟨_,_,cleanMap (e := List.range (slots t)) c,(readCons.mp p).1⟩

end FrontierResearch.Batch
