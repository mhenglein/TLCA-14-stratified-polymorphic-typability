import FrontierResearch.ContactProgram
import FrontierResearch.ContactSound

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply Job

def ReadJob (n : Nat) (v : Val) : Job → Prop
  | run e t x => Deriv n (e.map v) t (v x)

def Reads (n : Nat) (v : Val) (q : List Job) := ∀ j ∈ q, ReadJob n v j

def Feasible (n : Nat) (q : List Job) (s : Board) :=
  ∃ v, Scoped v ∧ Reads n v q ∧ Valid n v s

theorem readsShift : Reads n v (q.map (shift f)) ↔ Reads n (v ∘ f) q := by
  have h (j : Job) : ReadJob n v (shift f j) ↔ ReadJob n (v ∘ f) j := by
    cases j; simp [ReadJob,shift]
  simp [Reads,h]

theorem readsCons : Reads n v (j :: q) ↔ ReadJob n v j ∧ Reads n v q := by
  simp [Reads]

theorem readProtect : Valid n v (protect js e s) ↔
    (∀ i ∈ js, Clean (.fresh i) (e.map (v ∘ up))) ∧ Valid n (v ∘ up) s := by
  simp only [protect,validAppend,validGuard,validMove,env,List.forall_mem_map,Clean,
    Function.comp_apply]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
    ⟨Batch.freshOfZero,fun h => Nat.le_of_eq (depthFresh h)⟩)

theorem Step.back (a : Step js ks j q s r b) (h : Feasible n r b) :
    Feasible n (j :: q) s := by
  obtain ⟨v,c,p,t⟩ := h
  refine ⟨v ∘ up,fun _ => c _,?_⟩
  cases a <;>
    simp only [readsCons,ReadJob,push,readsShift,env,List.map_cons,List.map_map,
      validCons,readProtect,validAppend,validGuard,Holds,read,Function.comp_apply] at p t ⊢
  case var hit => exact ⟨⟨t.1 _ _ t.2.1 (.var (by simp [hit])),p⟩,t.2.2⟩
  case beta => exact ⟨⟨t.1 _ _ t.2.1 (.app (.lam (c 0) p.2.1) p.1),p.2.2⟩,t.2.2⟩
  case lambda =>
    rw [t.1]
    exact ⟨⟨putBack (.lam (c 0) p.1) t.2.1,p.2⟩,t.2.2⟩
  case apply =>
    obtain ⟨f,u,z⟩ := p
    obtain ⟨r,tr,g,fr,tail⟩ := t
    rw [r,packSilent (callFresh (fun i m => ⟨g i m _ (by simp),g i m _ (by simp)⟩))] at f
    exact ⟨⟨tr _ _ fr (.app f u),z⟩,tail⟩

theorem Finishes.sound (pos : 1 ≤ n) (h : Finishes n q s) : Feasible n q s := by
  induction h with
  | done h =>
    obtain ⟨v,c,b⟩ := h.fits pos
    exact ⟨v,c,by simp [Reads],b⟩
  | enter perm _ _ step _ ih =>
    obtain ⟨v,c,p,t⟩ := step.back ih
    exact ⟨v,c,fun _ m => p _ (perm.mem_iff.mp m),t⟩
  | contact perm ch sz ans _ ih =>
    obtain ⟨v,c,p,b⟩ := ih
    exact ⟨_,fun _ => c _,readsShift.mp p,(Valid.perm perm).mpr (ans.back pos sz ch c b)⟩

theorem May.sound (pos : 1 ≤ n) (h : May n t) : Typable n t := by
  obtain ⟨v,c,p,_⟩ := Finishes.sound pos h
  refine ⟨_,_,?_,(readsCons.mp p).1⟩
  exact List.forall_mem_map.mpr fun _ _ => c _

theorem Play.finish (h : Play n d s) : Finishes n [] s := by
  induction d generalizing s with
  | zero => exact .done h
  | succ d ih =>
    rw [Play] at h
    by_cases busy : ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t
    · obtain ⟨_,_,_,e,c⟩ := busy
      obtain ⟨_,sz,_,_,a,w⟩ := (h.2 e c).take
      exact .contact e c sz a (ih w)
    · exact .done (resting h.1 busy)

theorem Round.done (h : Round n P d [] s) : Play n d s := by
  induction d generalizing s with
  | zero => exact h.2
  | succ d ih =>
    rw [Round] at h
    rw [Play]
    refine ⟨h.2.1,fun e c => ?_⟩
    obtain ⟨k,f⟩ := h.2.2 e c
    refine ⟨k,fun ks sz b => ?_⟩
    obtain ⟨r,g,a,t⟩ := f ks sz b
    exact ⟨r,g,a,ih t⟩

theorem Against.finish (h : Against n k q s) : Finishes n q s := by
  induction k generalizing s q with
  | zero =>
    rw [Against] at h
    obtain ⟨rfl,d,p⟩ := h
    exact p.finish
  | succ k ih =>
    rw [Against] at h
    obtain ⟨d,p⟩ := h
    cases q with
    | nil => exact p.done.finish
    | cons j t =>
      have r : Service n (Against n k) (j :: t) s := by cases d <;> exact p.1
      obtain ⟨_,sj,f⟩ := (r (List.Perm.refl _)).take
      obtain ⟨_,sk,_,_,a,w⟩ := f.take
      exact .enter (List.Perm.refl _) sj sk a (ih w)

theorem Wins.may (h : Wins n t) : May n t := Against.finish h

end FrontierResearch.Contact
