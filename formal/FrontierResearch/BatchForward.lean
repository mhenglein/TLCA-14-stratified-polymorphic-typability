import FrontierResearch.BatchRead

namespace FrontierResearch.Batch
open Ty Job Msg Reply

/-- The size drops on every program step, including every request
or publication. Replay later has its own existence argument. -/
def loadTerm (n : Nat) : Term → Nat
  | .var _ => 2^n+2
  | .lam t => loadTerm n t + 2^n + 2
  | .app t u => loadTerm n t + loadTerm n u + 2^n + 2

def loadJob (n : Nat) : Job → Nat
  | run _ t _ => loadTerm n t
  | forward _ _ _ d => d+1

def load (n : Nat) (q : List Job) := (q.map (loadJob n)).sum

@[simp] theorem loadCons : load n (j :: q) = loadJob n j + load n q := by simp [load]

@[simp] theorem loadMove (f : Nat → Nat) (q : List Job) :
    load n (q.map (Job.move f)) = load n q := by
  induction q with
  | nil => rfl
  | cons j _ ih => cases j <;> simp only [List.map_cons,loadCons,ih,Job.move,loadJob]

def Prepared (n : Nat) (v : Val) : Job → Prop
  | run e t x => TrimEnv n (e.map v) ∧ ∃ flag, Reduced n (e.map v) t (v x) flag
  | forward e x y d => Trim n (v x) ∧
      ∃ a i j, Opens n (v x) a i ∧ Closes n (e.map v) a (v y) j ∧ i+j ≤ d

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

theorem resume (c : Scoped v) (h : Prepared n v (forward e x y d))
    (p : Plans n v q) (s0 : Valid v s) (ih : Shorter n (forward e x y d :: q)) :
    Execute n (forward e x y d :: q) s := by
  obtain ⟨tr,a,o,g,r,z,le⟩ := h
  generalize ey : v y = Y at z
  cases z with
  | @step i b k fr _ z =>
    obtain ⟨u,t⟩ := r.keep (c x) tr
    have b0 := (z.keep u t).1
    obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
    apply Execute.publish (i := i)
    apply ih _ _ _ (c.moreNames b0 b0 b0 b0)
    · simp only [plansCons,Prepared,envMore,moreUp,plansPush]
      exact ⟨⟨tr,a,o,k,r,z,by omega⟩,p⟩
    · simp only [validCons,Holds,read,moreUp,validAppend,protectMore,validLift]
      exact ⟨ey,fr,s0⟩
    · simp only [loadCons,loadJob,push,loadMove]; omega
  | nil =>
    generalize ex : v x = X at r
    cases r with
    | nil =>
      have keep : v ∘ link x y = v := by
        funext b
        by_cases e : b = x
        · subst b
          simp [link,ey,ex]
        simp [link,e]
      apply Execute.send
      apply ih v _ _ c
      · rwa [plansMove,keep]
      · rwa [validMove,keep]
      · simp only [loadCons,loadJob,loadMove]; omega
    | @step u b _ k l cu tu r =>
      obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
      have cb : Closed (.all b) := ex ▸ c x
      have tb : Trim n (.all b) := ex ▸ tr
      obtain ⟨i,f⟩ := pickFresh [b]
      let inner := openAt (.atom i) 0 b
      have ci : Closed inner := scopeOpen cb True.intro
      have co : Closed (openAt u 0 b) := scopeOpen cb cu
      have eq : inner.close i 0 = b := closeAfterOpen _ (f b (by simp))
      have key : depth i inner ≤ n := by rw [← levelClose ci,eq]; exact l
      have repl : replace i u inner = openAt u 0 b := by
        rw [replace,← betaClose (u := u) (x := i) ci,eq]
      apply Execute.request (i := i)
      apply ih _ _ _ (c.moreNames ci cu co ci)
      · simp only [plansCons,Prepared,envMore,moreUp,plansPush]
        rw [ey]
        exact ⟨⟨tb.2.openAt (d := 0) cu tu,a,k,0,r,.nil,by omega⟩,p⟩
      · simp only [validCons,Holds,read,moreUp,validLift]
        exact ⟨ex.trans (congrArg Ty.all eq.symm),key,repl,s0⟩
      · simp only [loadCons,loadJob,push,loadMove]; omega

end FrontierResearch.Batch
