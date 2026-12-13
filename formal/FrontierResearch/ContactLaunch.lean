import FrontierResearch.ContactTrace
import FrontierResearch.ContactComplete

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply Job

def Plan (n : Nat) (v : Val) : Job → Prop
  | run e t x => ∃ flag, Reduced n (e.map v) t (v x) flag

def Plans (n : Nat) (v : Val) (q : List Job) := ∀ j ∈ q, Plan n v j

theorem plansShift : Plans n v (q.map (shift f)) ↔ Plans n (v ∘ f) q := by
  have h (j : Job) : Plan n v (shift f j) ↔ Plan n (v ∘ f) j := by
    cases j; simp [Plan,shift]
  simp [Plans,h]

theorem plansCons : Plans n v (j :: q) ↔ Plan n v j ∧ Plans n v q := by
  simp [Plans]

theorem protection (h : Strong n v s) (e : w ∘ up = v)
    (fr : ∀ i ∈ js, Clean (.fresh i) (xs.map v)) : Strong n w (protect js xs s) := by
  rw [protect,strongAppend,strongMove,e,strongGuard]
  refine ⟨?_,h⟩
  intro i m y g
  obtain ⟨k,q,rfl⟩ := List.mem_map.mp g
  rw [show w (up k) = v k from congrFun e k]
  exact Nat.le_of_eq (depthFresh (fr i m _ (List.mem_map_of_mem q)))

theorem loadCons : load (j :: q) = loadJob j + load q := by simp [load]

theorem loadShift : load (q.map (shift f)) = load q := by
  have e : loadJob ∘ shift f = loadJob := by funext j; cases j; rfl
  simp [load,e]

def Shorter (n : Nat) (q : List Job) (P : List Job → Board → Prop) :=
  ∀ w r b, Proper n w → Plans n w r → Strong n w b → load r < load q → P r b

theorem arrowOpen (o : Opens n (.arr a b) t k) : t = .arr a b := by cases o; rfl

theorem launch (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (d : Reduced n (e.map v) t (v x) flag) (tail : Plans n v q)
    (ih : Shorter n (run e t x :: q) P) :
    New n (fun js => New n (fun ks =>
      ∃ r b, Step js ks (run e t x) q s r b ∧ P r b)) := by
  have cl : Clean (.scope 0) (e.map v) := List.forall_mem_map.mpr (fun i _ => (p i).1)
  have tr : TrimEnv n (e.map v) := List.forall_mem_map.mpr (fun i _ => (p i).2)
  obtain ⟨lower,give⟩ := reservation pos d cl tr
  refine ⟨lower,fun js size big => ?_⟩
  obtain ⟨fr,away,b,k,o,_,_⟩ := give js size.1 size.2 big
  have old {w : Val} (e0 : w ∘ up = v) := protection h e0 fr
  cases k with
  | @var _ i a lookup =>
    rw [List.getElem?_map] at lookup
    cases hit : e[i]? with
    | none => simp [hit] at lookup
    | some y =>
      rw [hit,Option.map_some] at lookup
      obtain rfl := Option.some.inj lookup
      let w := more v (v x) (v x) (v x) (v x) atom
      have z := p x
      refine ⟨0,fun _ _ _ => ⟨_,_,.var hit,ih w _ _ ?_ ?_ ?_ ?_⟩⟩
      · exact extend p ⟨z.1,z.1⟩ ⟨z.2,z.2⟩ ⟨z.1,z.1⟩ ⟨z.2,z.2⟩ (properAtom _)
      · simp only [push,plansShift,w,moreUp]; exact tail
      · refine strongCons.mpr ⟨?_,old moreUp⟩
        simp only [Good,w,atUp]
        exact ⟨size,away,o⟩
      · simp only [push,loadShift,loadCons,loadJob,nodes]; omega
  | @lam a _ t b _ ca ta body =>
    have z := arrowOpen o
    have cp := cleanView p z
    let w := more v a b a b atom
    refine ⟨0,fun _ _ _ => ⟨_,_,.lambda,ih w _ _
      (extend p cp.1 cp.2 cp.1 cp.2 (properAtom _)) ?_ ?_ ?_⟩⟩
    · simp only [plansCons,Plan,push,plansShift,List.map_cons,env,List.map_map,w,moreUp]
      exact ⟨⟨_,body⟩,tail⟩
    · refine strongCons.mpr ⟨?_,old moreUp⟩
      simp only [Good,w,atUp]
      exact ⟨size,away,z⟩
    · simp only [push,loadShift,loadCons,loadJob,nodes]; omega
  | @app _ funTerm a _ _ u _ fn arg =>
    have cc := fn.forget.closed cl
    have ct := fn.trim tr
    let w := more v a b (.arr a b) (.arr a b) atom
    have cw : Proper n w := extend p cc ct ⟨cc,cc⟩ ⟨ct,ct⟩ (properAtom _)
    have sent : Strong n w (transmit js 1 (up x) :: protect js e s) := by
      refine strongCons.mpr ⟨?_,old moreUp⟩
      simp only [Good,w,atUp]
      exact ⟨size,away,o⟩
    by_cases isLam : ∃ z, funTerm = .lam z
    · obtain ⟨t,rfl⟩ := isLam
      obtain ⟨_,_,_,_,core,i,m,_⟩ := fn.decompose
      cases core with
      | lam _ _ body =>
        cases i
        cases m
        refine ⟨0,fun _ _ _ => ⟨_,_,.beta,ih w _ _ cw ?_ sent ?_⟩⟩
        · simp only [plansCons,Plan,push,plansShift,List.map_cons,env,List.map_map,w,moreUp]
          exact ⟨⟨_,arg⟩,⟨_,body⟩,tail⟩
        · simp only [push,loadShift,loadCons,loadJob,nodes]; omega
    · have hd : HeadOpen funTerm := by
        cases funTerm with
        | lam t => exact (isLam ⟨t,rfl⟩).elim
        | _ => trivial
      apply fresh n [] [a,b,.arr a b]
      intro ks sz _ _ g
      refine ⟨_,_,.apply hd,ih w _ _ cw ?_ ?_ ?_⟩
      · simp only [plansCons,Plan,push,plansShift,env,List.map_map,w,moreUp]
        exact ⟨⟨_,fn⟩,⟨_,arg⟩,tail⟩
      · obtain ⟨st,base⟩ := strongCons.mp sent
        rw [strongCons,strongCons,strongAppend,strongGuard]
        refine ⟨⟨sz,g _ (by simp [w,more]),viewFlat _ rfl⟩,st,?_,base⟩
        intro i m y hit
        rcases (by simpa using hit : y = 0 ∨ y = 1) with rfl | rfl
        · exact Nat.le_of_eq (g a (by simp) i m)
        · exact Nat.le_of_eq (g b (by simp) i m)
      · simp only [push,loadShift,loadCons,loadJob,nodes]; omega

end FrontierResearch.Contact
