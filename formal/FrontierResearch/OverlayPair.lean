import FrontierResearch.OverlayTree
import FrontierResearch.UniversalLimit

namespace FrontierResearch.Overlay
open Term Ty Relay Switch Hide

def left (k : Nat) := Term.app (trail k (.app (.var 0) dummy)) ident
def right (t : Term) := Term.app (.var 0) (payload t)
def arm (w : Term) := Term.lam (row [w])
def head (k : Nat) := ManyCalls.probe 1 k

theorem armForm (c : Scoped 1 w) (f : Final w) : Scoped 0 (arm w) ∧ Final (arm w) :=
  ⟨⟨Nat.zero_lt_succ _,c.ren (ρ := Nat.succ) (by intro i h; omega)⟩,
    (Final.var.app (f.renamed Nat.succ) rfl).lam.lam⟩

theorem leftForm (k) : Scoped 0 (arm (left k)) ∧ Final (arm (left k)) := by
  have f : Final (.app (.var 0) dummy) := Final.var.app (.lam (.lam (.lam .var))) rfl
  exact armForm ⟨closedTrail k ⟨Nat.zero_lt_one,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩
    ((normalTrail k f rfl).app (.lam .var) (flatTrail _ rfl))

theorem rightForm (t) : Scoped 0 (arm (right t)) ∧ Final (arm (right t)) := by
  have u : Scoped 1 (payload t) := (scopedIff _).mpr
    (Nat.le_trans ((scopedIff _).mp (payloadForm t).1) (by decide))
  exact armForm ⟨Nat.zero_lt_one,u⟩ (Final.var.app (payloadForm t).2.1 rfl)

theorem pairTree (le : n ≤ k+1) :
    Tree n 1 (gate k (arm u) (arm v)) [u,v] :=
  .join le (.bind (.leaf (ts := [u]))) (.bind (.leaf (ts := [v])))

theorem armType (pos : 2 ≤ n) (cp : Closed p) (x : Deriv n [p] w a) :
    Deriv n [] (arm w) (.arr p answer) := by
  apply Deriv.lam cp
  apply buildRow pos (by simp [Clean,cp])
  intro t h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨_,x⟩

theorem call (pos : 2 ≤ n) (s : Deriv n [] (first k) p) (x : Deriv n [p] w a) :
    Deriv n [] (.app (head k) (arm w)) answer := by
  have f := armType pos (s.closed (by simp [Clean])) x
  exact .app (.lam (f.closed (by simp [Clean])) (.app (.var rfl) (weakenClosed s))) f

theorem leftType (pos : 2 ≤ n) (k : Nat) :
    Deriv n [.arr port (waitFor k port)] (left k) (waitFor 1 answer) := by
  have v := dummyType n
  exact .app (trailType pos k (v.closed (by simp [Clean]))
    (.app (.var rfl) (weakenClosed v))) (weakenClosed (identityType n))

/-- Both calls even have the same output in the empty environment. -/
theorem apart (pos : 2 ≤ n) (k : Nat) (t : Term) :
    Deriv n [] (gate k (.app (head k) (arm (left k))) (.app (head k) (arm (right t)))) answer := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨Γ,a,_,d⟩ := monotone (n := 1) (m := n) (by omega) (payloadForm t).2.2
  have u : Deriv n [] (payload t) a := by
    simpa using cutEnv d (k := 0) ((scopedIff _).mp (payloadForm t).1)
  exact share pos k c (call pos (monoFirst k c ((dummyType n).closed c)) (leftType pos k))
    (call pos (monoFirst k c (u.closed c)) (.app (.var rfl) (weakenClosed u)))

theorem buildPair (pos : 2 ≤ n) (k : Nat) (ok : Typable n t) :
    Deriv n [] (.app (head k) (gate k (arm (left k)) (arm (right t)))) answer := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  have p := monoFirst (n := n) k c ((dummyType n).closed c)
  have l := armType pos (p.closed c) (leftType pos k)
  have r := armType (w := right t) (a := waitFor k port) pos (p.closed c) (.app (.var rfl) (weakenClosed (payloadType pos ok)))
  exact .app (.lam (l.closed c) (.app (.var rfl) (weakenClosed p))) (share pos k c l r)

theorem together (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (.app (head k) (gate k (arm (left k)) (arm (right t)))) ↔ Typable n t := by
  refine ⟨fun h => ?_,fun ok => ⟨[],_,by simp [Clean],buildPair pos k ok⟩⟩
  have z := h.step .root
  change Typable n ((Term.app (.var 0) (first k)).subst (single _)) at z
  rw [subst,subst,(Silent.firstScoped k).keepSub (by simp)] at z
  have d := ((pairTree (u := left k) (v := right t) le).flatten pos (fun _ => first k)).mp z
  obtain ⟨Γ,a,_,_,x,w⟩ := Overlap.unpack d
  have c : Ready n _ := ⟨x.allClean,x.allTrim⟩
  have b := ((collectRow pos _ c).1 (w.trim c.trim) w.forget)
  obtain ⟨_,l⟩ := b (left k) (by simp)
  obtain ⟨_,r⟩ := b (right t) (by simp)
  obtain ⟨_,p⟩ := x.atSlot 0 (by decide)
  have lock := (firstLocked p.forget x.clean le).2
  have y := (Route.replace (v := dummy) .atCall r c.clean (Word.lookup (by decide)) lock).1
  have j := Route.replace (.left (trailRoute k (v := payload t) .atCall)) l c.clean
    (Word.lookup (by decide)) lock
  have call' : Deriv n (a 0 :: Γ) _ _ := j.2 y
  have f := call'.plug p.forget x.clean
  rw [subst,trailSub,subst,subst,(payloadForm t).1.keepSub (by simp)] at f
  obtain ⟨_,s⟩ := (deliver k (payload t)).fn (v := ident)
  exact Hide.unpack (by omega) ((show Typable n _ from ⟨_,_,x.clean,f⟩).steps s)

end FrontierResearch.Overlay
