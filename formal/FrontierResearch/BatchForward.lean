import FrontierResearch.BatchRead

namespace FrontierResearch.Batch
open Ty Job Msg Reply

/-- The size drops on every program step, including every request
or publication. Replay later has its own existence argument. -/
def loadTerm (n : Nat) : Term → Nat
  | .var _ => blockLimit n + 2
  | .lam t => loadTerm n t + blockLimit n + 1
  | .app t u => loadTerm n t + loadTerm n u + 3 * blockLimit n + 2

def loadJob (n : Nat) : Job → Nat
  | run _ t _ d => loadTerm n t + d
  | forward _ _ d => d+1

def load (n : Nat) (q : List Job) := (q.map (loadJob n)).sum

@[simp] theorem loadCons : load n (j :: q) = loadJob n j + load n q := by simp [load]

@[simp] theorem loadMove (f : Nat → Nat) (q : List Job) :
    load n (q.map (Job.move f)) = load n q := by
  induction q with
  | nil => rfl
  | cons j _ ih => cases j <;> simp only [List.map_cons,loadCons,ih,Job.move,loadJob]

def Prepared (n : Nat) (v : Val) : Job → Prop
  | run e t x d => TrimEnv n (e.map v) ∧ (v x).leading ≤ d ∧
      ∃ flag, Reduced n (e.map v) t (v x) flag
  | forward x y d => Trim n (v x) ∧ ∃ j, Opens n (v x) (v y) j ∧ j ≤ d

def Plans (n : Nat) (v : Val) (q : List Job) := ∀ j ∈ q, Prepared n v j

theorem plansMove {q : List Job} :
    Plans n v (q.map (Job.move f)) ↔ Plans n (v ∘ f) q := by
  have h (j : Job) : Prepared n v (j.move f) ↔ Prepared n (v ∘ f) j := by
    cases j <;> simp [Prepared, Job.move]
  simp [Plans,h]

@[simp] theorem plansCons : Plans n v (j :: q) ↔ Prepared n v j ∧ Plans n v q := by
  simp [Plans]

@[simp] theorem plansPush : Plans n (more v a b c d) (push q) ↔ Plans n v q :=
  plansMove

@[simp] theorem envMore : (env e).map (more v a b c d) = e.map v := by
  rw [env,List.map_map]; rfl

@[simp] theorem protectMore : Valid (more v a b c d) (protect i e) ↔
    Clean (.fresh i) (e.map v) := readProtect

def Shorter (n : Nat) (q : List Job) :=
  ∀ w t b, Scoped w → Plans n w t → Valid w b → load n t < load n q → Execute n t b

theorem properReserve : Proper n (fun x => .atom (reserve k x)) := fun _ => ⟨True.intro,True.intro⟩

theorem freeOpens (h : Opens n a b j) : Opens n (free k a) (free k b) j := by
  induction h with
  | nil => exact .nil
  | @step u b _ _ l c t _ ih =>
    have f := properReserve (n := n) (k := k)
    have e : free k (openAt u 0 b) = openAt (free k u) 0 (free k b) := subOpen b f
    rw [e] at ih
    exact .step (by rw [subLevel _ f]; exact l) (freeClosed c) (subTrim t f) ih

theorem freeLeading (a : Ty) : (free k a).leading = a.leading := by
  induction a <;> simp_all [free,sub,leading]

theorem freePlan (h : Prepared n v j) : Prepared n (free k ∘ v) j := by
  cases j with
  | run e t x d =>
    obtain ⟨g,l,b,r⟩ := h
    have f := properReserve (n := n) (k := k)
    rw [Prepared,Function.comp_apply,freeLeading,← List.map_map]
    refine ⟨?_,l,b,r.replace f⟩
    intro a m
    obtain ⟨u,t,rfl⟩ := List.mem_map.mp m
    exact subTrim (g _ t) f
  | forward =>
    obtain ⟨g,l,p,z⟩ := h
    exact ⟨subTrim g properReserve,l,freeOpens p,z⟩

theorem resume (c : Scoped v) (h : Prepared n v (forward x y d))
    (p : Plans n v q) (s0 : Valid v s)
    (fr : ∀ x, (v x).ok (.fresh (newKey s))) (ih : Shorter n (forward x y d :: q)) :
    Execute n (forward x y d :: q) s := by
  obtain ⟨tr,j,r,le⟩ := h
  generalize ex : v x = X at r
  generalize ey : v y = Y at r
  cases r with
  | nil =>
    have keep := valueLink (ex.trans ey.symm)
    apply Execute.send
    apply ih v _ _ c
    · rwa [plansMove,keep]
    · rwa [validMove,keep]
    · simp only [loadCons,loadJob,loadMove]; omega
  | @step u b _ k l cu tu r =>
    obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
    have cb : Closed (.all b) := ex ▸ c x
    have tb : Trim n (.all b) := ex ▸ tr
    let i := newKey s
    let inner := openAt (.atom i) 0 b
    have f : b.ok (.fresh i) := by
      have h := fr x
      rw [ex] at h
      exact h
    have ci : Closed inner := scopeOpen cb True.intro
    have co : Closed (openAt u 0 b) := scopeOpen cb cu
    have eq : inner.close i 0 = b := closeAfterOpen _ f
    have key : depth i inner ≤ n := by rw [← levelClose ci,eq]; exact l
    have repl : replace i u inner = openAt u 0 b := by
      rw [replace,← betaClose (u := u) (x := i) ci,eq]
    apply Execute.request
    apply ih _ _ _ (c.moreNames ci cu co ci)
    · simp only [plansCons,Prepared,moreUp,plansPush]
      rw [ey]
      exact ⟨⟨tb.2.openAt (d := 0) cu tu,k,r,by omega⟩,p⟩
    · simp only [validCons,Holds,read,moreUp,validLift]
      exact ⟨ex.trans (congrArg Ty.all eq.symm),key,repl,s0⟩
    · simp only [loadCons,loadJob,push,loadMove]; omega

end FrontierResearch.Batch
