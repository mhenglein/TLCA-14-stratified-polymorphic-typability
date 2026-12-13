import FrontierResearch.Switch

namespace FrontierResearch.Mixed
open Term Switch Ty

def left := first 1
def right := ident.discard
def force (k : Nat) := Term.lam (.app dup (.app (.var 0) (first k)))
def select (g t : Term) := Term.app (.app g ident) t
def run (k : Nat) (g h : Term) := (select g (force k)).app (select h right)
def receiver (k : Nat) := Term.lam (run k (.var 0) (.var 0))

abbrev S := selector 0
abbrev X := waitFor 1 S

theorem forceRen (k : Nat) (ρ : Nat → Nat) : (force k).ren ρ = force k := by
  simp only [force,ren,firstRen]
  rfl

theorem receiverRen (k : Nat) (ρ : Nat → Nat) :
    (receiver k).ren ρ = receiver k := by
  simp only [receiver,run,select,ren,forceRen]
  rfl

theorem rightType : Deriv 2 [] right X :=
  (projectionType 0 2).discard (by simp [Clean])

theorem forceType (k : Nat) : Deriv 2 [] (force k) (.arr X S) := by
  have s := selectorClosed 0
  have x := waitClosed 1 s
  have p : Deriv 2 [X] (.var 0) X := .var rfl
  have d := skipCall (r := 0) p (Nat.le_refl _) s (selectorClosed k)
  have b : Deriv 2 [X] (first k) (selector k) := by
    have a := (projectionType k 2).shift (b := X) (by simp [Clean])
    rwa [shift,firstRen] at a
  have y : Deriv 2 [S,X] (.var 0) S := .var rfl
  exact .lam x (.app (.lam s (.app (startCall y (Nat.le_refl _) s) y)) (.app d b))

theorem acceptsLeft (k : Nat) : Typable 2 (.app (receiver k) left) := by
  let a : Ty := .arr S X
  have s := selectorClosed 0
  have c : Closed a := ⟨s,waitClosed 1 s⟩
  have p : Deriv 2 [a] (.var 0) a := .var rfl
  have i : Deriv 2 [a] ident S := (projectionType 0 2).shift (by simp [Clean])
  have pick : ∀ t b, Deriv 2 [a] t b → Deriv 2 [a] (select (.var 0) t) S :=
    fun _ _ d => .app (skipCall (r := 0) (.app p i) (Nat.le_refl _) s
      (d.closed (by simp [Clean,c]))) d
  have f := (forceType k).shift (b := a) (by simp [Clean])
  rw [shift,forceRen] at f
  have v := rightType.shift (b := a) (by simp [Clean])
  exact ⟨[],S,by simp [Clean],
    .app (.lam c (.app (startCall (pick _ _ f) (Nat.le_refl _) s) (pick _ _ v)))
      (monoFirst 1 (by simp [Clean]) s)⟩

theorem acceptsRight (k : Nat) : Typable 2 (.app (receiver k) right) := by
  have s := selectorClosed 0
  have c := waitClosed 1 s
  have p : Deriv 2 [X] (.var 0) X := .var rfl
  have i : Deriv 2 [X] ident S := (projectionType 0 2).shift (by simp [Clean])
  have id : Deriv 2 [X] (.app (.var 0) ident) S :=
    .app (skipCall (r := 0) p (Nat.le_refl _) s s) i
  have pick : ∀ t b, Deriv 2 [X] t b → Deriv 2 [X] (select (.var 0) t) b :=
    fun _ _ d => .app (startCall id (Nat.le_refl _) (d.closed (by simp [Clean,c]))) d
  have f := (forceType k).shift (b := X) (by simp [Clean])
  rw [shift,forceRen] at f
  have v := rightType.shift (b := X) (by simp [Clean])
  exact ⟨[],S,by simp [Clean],.app (.lam c (.app (pick _ _ f) (pick _ _ v))) rightType⟩

def feed (k : Nat) (v : Term) := trail k (.app (.var 0) v)

def split (k : Nat) (u v w : Term) :=
  Term.app (.lam (.app (.app (.var 1) (.app (.var 0) u))
    (run k (feed k v) (feed k w)))) (first k)

theorem runSub (k : Nat) (g h u : Term) :
    (run k g h).subst (single u) = run k (g.subst (single u)) (h.subst (single u)) := by
  have e : (force k).subst (single u) = force k := by
    have q := eraseArgument (force k) u
    rwa [shift,forceRen] at q
  simp only [run,select,subst,e]
  rfl

theorem firstMove (k : Nat) :
    Beta (pair k (receiver k) left right) [.fn,.body,.arg] (split k left right right) := by
  have e := runSub k (.var 0) (.var 0) (feed k right)
  have q := Beta.root (b := run k (.var 0) (.var 0)) (u := feed k right)
  rw [e] at q
  unfold pair active shift
  rw [receiverRen,receiverRen]
  exact .fn (.body (.arg q))

theorem moveAcross (le : n ≤ k+1) :
    SwapStep n (split k left right right) (split k right right left) :=
  .root le (.both (.right .atCall)
    (.right (.left (.left (trailRoute k .atCall)))))

theorem remove (k i : Nat) (σ : Nat → Term) :
    Steps k (trail k ((delay i k).subst σ)) (σ i) := by
  induction k generalizing i σ with
  | zero => exact .nil
  | succ k ih =>
    have e : (delay i (k+1)).subst σ = ((delay i k).subst σ).discard := by
      rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
      rw [renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]
    rw [e,trail]
    have b : Beta (.app ((delay i k).subst σ).discard ident) [] ((delay i k).subst σ) := by
      have x := Beta.root (b := ((delay i k).subst σ).shift) (u := ident)
      rwa [eraseArgument] at x
    obtain ⟨_,s⟩ := trailStep k b
    exact .cons s (ih i σ)

theorem project (k : Nat) (t : Term) :
    Steps (k+1) (trail k (.app (first k) t)) t := by
  obtain ⟨_,e⟩ := trailStep k (Beta.root (b := delay 0 k) (u := t))
  exact .cons e (remove k 0 (single t))

theorem liftSteps (p : Steps j a b) (f : Term → Term)
    (g : ∀ {s t u}, Beta s t u → ∃ q, Beta (f s) q (f u)) :
    Steps j (f a) (f b) := by
  induction p with
  | nil => exact .nil
  | cons z _ ih =>
    obtain ⟨_,e⟩ := g z
    exact .cons e ih

theorem exposeMixed (d : Typable n (split k right right left)) :
    Typable n (.app dup (first k)) := by
  have x := (d.step .root).argument
  change Typable n ((run k (feed k right) (feed k left)).subst (single (first k))) at x
  rw [runSub,feed,feed,trailSub,trailSub] at x
  have b := liftSteps (project k right)
    (fun t => run k t (trail k (.app (first k) left)))
    (fun h => ⟨_,.fn (.fn (.fn h))⟩)
  have e := liftSteps (project k left) (fun t => run k right t)
    (fun h => ⟨_,.arg (.fn (.fn h))⟩)
  have t := (x.steps b).steps e
  have z : Typable n (.app (force k) ident) :=
    (((t.step (.fn (.fn .root))).step (.fn .root)).step
      (.arg (.fn .root))).step (.arg .root)
  have g := z.step .root
  change Typable n (.app dup (.app ident ((first k).subst (single ident)))) at g
  have fix := eraseArgument (first k) ident
  rw [shift,firstRen] at fix
  rw [fix] at g
  exact g.step (.arg .root)

/-- Both ordinary tests pass at two. Sharing via a projection of
arity k+1 costs exactly k+2. -/
theorem mixedCost (k n : Nat) :
    Typable 2 (.app (receiver k) left) ∧ Typable 2 (.app (receiver k) right) ∧
      (Typable n (test k (receiver k) left right) ↔ k+2 ≤ n) := by
  refine ⟨acceptsLeft k,acceptsRight k,?_,?_⟩
  · intro h
    by_cases hi : k+2 ≤ n
    · exact hi
    have p : n ≤ k+1 := by omega
    have b := h.body.argument
    have q := (b.step (firstMove k)).swap (moveAcross p)
    exact (projectionOrder k n).mp (exposeMixed q)
  · intro hi
    exact (independent hi).mpr
      ⟨⟨[],_,by simp [Clean],projectionType 1 n⟩,monotone (by omega) (acceptsRight k)⟩

end FrontierResearch.Mixed
