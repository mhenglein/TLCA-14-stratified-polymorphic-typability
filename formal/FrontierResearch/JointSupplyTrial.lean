import FrontierResearch.JointSupplyInclude

namespace FrontierResearch.JointSupply
open Term Shell MixedLower

/-- The three slots in order are X, Z and Y. Both calls share
λx.x Y ... Y. The first call's result is discarded. -/
def many : Nat → Term
  | 0 => .var 0
  | j+1 => .app (many j) (.var 3)

def trial (j d e : Nat) : Term :=
  .app (.lam (.app (.lam (.app (.var 1) (delay 3 e)))
    (.app (.var 0) (delay 1 d)))) (.lam (many j))

def repeatY : Nat → Expr 4
  | 0 => .slot 0
  | j+1 => .join (repeatY j) (.slot 3)

def waitAt (i : Fin m) : Nat → Expr m
  | 0 => .slot i
  | d+1 => .later (waitAt i d)

def trialGraph (j d e : Nat) : Expr 3 :=
  .bind .blank (.bind (repeatY j)
    (.bind (.check 1 0 (waitAt 2 d)) (.check 2 1 (waitAt 4 e))))

theorem compileMany (p j) : Compile p (extend (plain 3) .value) (many j) (repeatY j) := by
  induction j with
  | zero => exact .slot (s := extend (plain 3) .value) (i := 0) rfl
  | succ _ ih => exact .join ih (.slot (s := extend (plain 3) .value) (i := 3) rfl)

theorem headMany (j) : Origin (repeatY j) 0 j := by
  induction j with
  | zero => exact .slot
  | succ _ ih => exact .join ih

theorem heldName (i d) : delay i d = hold d (.var i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [hold,← ih,delay]
    exact congrArg Term.lam (Switch.delayMap i (i+1) d Nat.succ rfl).symm

theorem compileWait {s : Modes m} {i : Fin m} (w : s i = .value) (d) :
    Compile p s (delay i.val d) (waitAt i d) := by
  rw [heldName]
  induction d with
  | zero => exact .slot w
  | succ _ ih => exact .later ih

theorem delayedName (h : p ≤ d) (i) : delayed p (delay i d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨hold j (.var i),?_⟩
  rw [heldName,Nat.add_comm]
  clear h
  induction p with
  | zero => rfl
  | succ p ih => rw [← Nat.add_assoc,hold,hold,ih]

theorem compileLong (p) (w : p+1 ≤ j) (l : p-1 ≤ d) (r : p-1 ≤ e) :
    Compile p (plain 3) (trial j d e) (trialGraph j d e) := by
  apply Compile.shared
  · exact compileMany ..
  · exact .here (headMany _) w
  · simp only [shift,ren,Switch.delayMap 3 4 e (liftIndex Nat.succ) rfl,
      Switch.delayMap 1 2 d Nat.succ rfl]
    apply Compile.bind
    · apply Compile.use (s := double (plain 3)) (i := 1) (j := 0) rfl
      · exact compileWait (i := 2) rfl d
      · exact delayedName l 2
    · apply Compile.use (s := extend (double (plain 3)) .value) (i := 2) (j := 1) rfl
      · exact compileWait (i := 4) rfl e
      · exact delayedName r 4
  · exact fun h => h.1.1 rfl

theorem compileTrial (p) (l : p-1 ≤ d) (r : p-1 ≤ e) :
    Compile p (plain 3) (trial (p+1) d e) (trialGraph (p+1) d e) :=
  compileLong p (Nat.le_refl _) l r

theorem waitFacts {s : Fin m → Series} (g : ∀ i, Present (s i)) (pos : 1 ≤ n)
    (v : Read n s (waitAt i d) b) (z : (s i).hit 0 k) :
    b.height = (s i).height + d ∧ b.hit d k := by
  induction d generalizing b with
  | zero =>
    cases v with
    | slot _ l => exact ⟨l.eq.symm,l.send _ _ z⟩
  | succ d ih =>
    cases v with
    | later _ w l =>
      obtain ⟨e,h⟩ := ih w
      have a := w.tall g
      have f := l.eq
      have y := l.send d k h
      simp only [Series.drop] at f y
      exact ⟨by omega,by rwa [Nat.add_comm]⟩

theorem waitLong {s : Fin m → Series}
    (v : Read n s (waitAt i d) b) (z : (s i).hit 0 k) (h : (s i).long 0) :
    b.hit d k ∧ b.long d := by
  induction d generalizing b with
  | zero =>
    cases v with
    | slot _ l => exact ⟨l.send _ _ z,(l.keep _ _ z).mp h⟩
  | succ d ih =>
    cases v with
    | later _ w l =>
      obtain ⟨e,u⟩ := ih w
      rw [Nat.add_comm]
      exact ⟨l.send d _ e,(l.keep d _ e).mp u⟩

theorem firstFacts {s : Fin m → Series} (g : ∀ i, Present (s i)) (pos : 1 ≤ n)
    (v : Read n s (.check i j (waitAt l d)) b) (z : (s l).hit 0 k) :
    (s i).height = (s l).height + d ∧ (s i).hit d k ∧ ((s l).long 0 → (s i).long d) := by
  cases v with
  | check _ t h _ =>
    obtain ⟨e,w⟩ := waitFacts g pos t z
    exact ⟨h.eq.symm.trans e,h.send _ _ w,fun p => (h.keep _ _ w).mp (waitLong t z p).2⟩

/-- Two independent consequences of the comparison at the shared input.
In the equal-delay case at the last call the two arities must agree. -/
theorem trialNecessary {r : Nat → Nat}
    {s : Fin 3 → Series} (g : Seed (p+2) r s)
    (v : Read (p+2) s (trialGraph j d e) b) :
      (s 0).height + d = (s 1).height + e ∧ (d = e → ((s 0).long 0 ∨ d+1 = j) → r 0 = r 1) := by
  cases v with
  | @bind _ _ _ _ x _ _ _ a h _ =>
    have gx : ∀ i, Valid (p+2) ((push x s) i) := pushAll a.valid (fun i => (g i).1)
    have px := pushAll (a.present (Seed.present g)) (Seed.present g)
    cases h with
    | @bind _ _ _ _ y _ _ _ b t _ =>
      have py := pushAll (b.present px) px
      cases t with
      | @bind _ _ _ _ w _ _ _ f z _ =>
        obtain ⟨ex,hx,long⟩ := firstFacts py (by omega) f (k := r 0) (g 0).2
        change x.height = (s 0).height + d at ex
        cases z with
        | check _ t l _ =>
          have av := pushAll (f.present py) py
          obtain ⟨ez,hz⟩ := waitFacts av (by omega) t (k := r 1) (g 1).2
          have e' := l.eq
          change _ = x.height at e'
          change _ = (s 1).height + e at ez
          refine ⟨ex.symm.trans (e'.symm.trans ez),?_⟩
          intro ed demanded
          subst e
          have z : x.hit d (r 1) := l.send _ _ hz
          apply a.valid.same _ _ _ hx z
          rcases demanded with h|eqp
          · exact long h
          subst j
          rw [repeatY] at b
          cases b with
          | join _ head _ _ call =>
            have cmp := ((headMany d).principal head gx).2
            have q := backCall (MixedBuild.dropValid (gx 0) d) cmp call
            have m : (x.drop d).hit 0 (r 0) := hx
            exact (q _ m).1

end FrontierResearch.JointSupply
