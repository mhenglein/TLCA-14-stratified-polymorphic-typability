import FrontierResearch.BatchProgram
import FrontierResearch.BatchComplete

namespace FrontierResearch.Batch
open Ty Msg Reply Job

def Interprets (n : Nat) (v : Val) : Job → Prop
  | run e t x => Deriv n (e.map v) t (v x)
  | forward e x y _ => ∀ t, Deriv n (e.map v) t (v x) → Deriv n (e.map v) t (v y)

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

theorem Execute.sound (h : Execute n q s) : Feasible n q s := by
  induction h with
  | finish r =>
    obtain ⟨v,c,b⟩ := r.sound
    exact ⟨v,c,by simp [Reads],b⟩
  | var l _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    rw [readCons] at p
    exact ⟨v,c,readCons.mpr ⟨p.1 _ (.var (by simp [l])),p.2⟩,b⟩
  | beta _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    simp only [readCons,Interprets,env,List.map_cons,List.map_map,push,readMove] at p
    obtain ⟨u,t,g,l⟩ := p
    exact ⟨_,c.pull up,readCons.mpr ⟨g _ (.app (.lam (c 0) t) u),l⟩,(validMove _ _ _).mp b⟩
  | callFn _ _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    simp only [readCons,Interprets,env,List.map_map,push,readMove] at p
    obtain ⟨f,u,g,l⟩ := p
    obtain ⟨a,t⟩ := validCons.mp b
    rw [show v 2 = .arr (v 0) (v 1) from a] at f
    exact ⟨_,c.pull up,readCons.mpr ⟨g _ (.app f u),l⟩,(validMove _ _ _).mp t⟩
  | lambda _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    simp only [readCons,Interprets,env,List.map_cons,List.map_map,push,readMove] at p
    obtain ⟨t,g,l⟩ := p
    obtain ⟨a,w⟩ := validCons.mp b
    rw [show v 2 = .arr (v 0) (v 1) from a] at g
    exact ⟨_,c.pull up,readCons.mpr ⟨g _ (.lam (c 0) t),l⟩,(validMove _ _ _).mp w⟩
  | send _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    rw [readMove] at p
    rw [validMove] at b
    refine ⟨_,c.pull _,readCons.mpr ⟨?_,p⟩,b⟩
    simp [Interprets,link]
  | publish _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    simp only [readCons,Interprets,env,List.map_map,push,readMove] at p
    obtain ⟨g,l⟩ := p
    obtain ⟨a,t⟩ := validCons.mp b
    rw [validAppend,readProtect,liftBoard,validMove] at t
    refine ⟨_,c.pull up,readCons.mpr ⟨?_,l⟩,t.2⟩
    intro z d
    simp only [Holds,read] at a
    rw [Function.comp_apply,a]
    exact .gen t.1 (g z d)
  | request _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    simp only [readCons,Interprets,env,List.map_map,push,readMove] at p
    obtain ⟨g,l⟩ := p
    simp only [validCons,Holds,read,liftBoard,validMove] at b
    obtain ⟨a,t,y,w⟩ := b
    refine ⟨_,c.pull up,readCons.mpr ⟨?_,l⟩,w⟩
    intro z d
    rw [Function.comp_apply,a] at d
    have op := Deriv.inst d (by rw [levelClose (c 0)]; exact t) (c 1)
    rw [betaClose (c 0)] at op
    exact g z (y ▸ op)

theorem Accept.sound (h : Accept n t) : Typable n t := by
  obtain ⟨k,d⟩ := h
  obtain ⟨v,c,p,_⟩ := d.sound
  exact ⟨_,_,cleanMap (e := List.range k) c,(readCons.mp p).1⟩

end FrontierResearch.Batch
