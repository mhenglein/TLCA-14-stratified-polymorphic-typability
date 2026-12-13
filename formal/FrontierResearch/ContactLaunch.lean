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

theorem plansClear (g : Plans n v q) (k : Nat) : Plans n (clear n k v) q := by
  intro j m
  have a := g _ m
  cases j with
  | run =>
    obtain ⟨flag,d⟩ := a
    exact ⟨flag,by simpa only [List.map_map,clear,rise,Function.comp_def] using d.replace (properInc n k (blockLimit n))⟩

theorem labelsMove (m : Msg) : labels (move m) = labels m := by
  cases m with
  | post _ u => cases u <;> rfl
  | _ => rfl

theorem sentLower (e : List Nat) (s : Board) (n x : Nat) :
    Lower (transmit (early n s) 1 (up x) :: protect (early n s) e s)
      (base s + blockLimit n) := by
  have z : Below (early n s) (base s + blockLimit n) := fun _ m => (List.mem_range'_1.mp m).2
  intro m p
  rcases List.mem_cons.mp p with rfl | t
  · exact z
  rcases List.mem_append.mp t with g | g
  · obtain ⟨i,m,a⟩ := List.mem_flatMap.mp g
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp a
    simpa [Below,labels] using z i m
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
    rw [labelsMove]
    exact fun _ p => Nat.lt_of_lt_of_le (lowerBase s a m _ p) (Nat.le_add_right _ _)

theorem launch (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (fresh : ∀ y, Away (early n s) (v y))
    (d : Reduced n (e.map v) t (v x) flag) (tail : Plans n v q)
    (ih : Shorter n (run e t x :: q) P) :
    ∃ r b, Step (early n s) (late n s) (run e t x) q s r b ∧ P r b := by
  have cl : Clean (.scope 0) (e.map v) := List.forall_mem_map.mpr (fun i _ => (p i).1)
  have tr : TrimEnv n (e.map v) := List.forall_mem_map.mpr (fun i _ => (p i).2)
  let js := early n s
  have size : Size n js := lotSize _ _
  have fr : ∀ i ∈ js, Clean (.fresh i) (e.map v) := fun i m =>
    List.forall_mem_map.mpr (fun y _ => Batch.freshOfZero (Nat.le_of_eq (fresh y i m)))
  have away := fresh x
  obtain ⟨b,k,_,_,o,_⟩ := dispatch pos d cl tr size.1 size.2 away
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
      refine ⟨_,_,.var hit,ih w _ _ ?_ ?_ ?_ ?_⟩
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
    refine ⟨_,_,.lambda,ih w _ _
      (extend p cp.1 cp.2 cp.1 cp.2 (properAtom _)) ?_ ?_ ?_⟩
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
        refine ⟨_,_,.beta,ih w _ _ cw ?_ sent ?_⟩
        · simp only [plansCons,Plan,push,plansShift,List.map_cons,env,List.map_map,w,moreUp]
          exact ⟨⟨_,arg⟩,⟨_,body⟩,tail⟩
        · simp only [push,loadShift,loadCons,loadJob,nodes]; omega
    · have hd : HeadOpen funTerm := by
        cases funTerm with
        | lam t => exact (isLam ⟨t,rfl⟩).elim
        | _ => trivial
      let k := base s + blockLimit n
      let w' := clear n k w
      have ready : Plans n w (run (env e) funTerm 2 :: run (env e) u 0 :: push q) := by
        simp only [plansCons,Plan,push,plansShift,env,List.map_map,w,moreUp]
        exact ⟨⟨_,fn⟩,⟨_,arg⟩,tail⟩
      refine ⟨_,_,.apply hd,ih w' _ _ (clearProper cw k) (plansClear ready k) ?_ ?_⟩
      · obtain ⟨st,baseOk⟩ := strongCons.mp (clearStrong sent (sentLower e s n x))
        rw [strongCons,strongCons,strongAppend,strongGuard]
        have new : ∀ y, Away (late n s) (w' y) := fun y => riseAway _ _ _
        refine ⟨⟨lotSize _ _,new 2,viewFlat _ rfl⟩,st,?_,baseOk⟩
        intro i m y _
        exact Nat.le_of_eq (new y i m)
      · simp only [push,loadShift,loadCons,loadJob,nodes]; omega

end FrontierResearch.Contact
