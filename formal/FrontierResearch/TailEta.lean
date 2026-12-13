import FrontierResearch.TailGap
import FrontierResearch.EtaRun

namespace FrontierResearch.Tail
open Ty Term Uniform Relay Switch

theorem arityLE (d : Reduced n Γ t a q) : arity t ≤ a.rightLen := by
  induction d with
  | var | app => exact Nat.zero_le _
  | lam _ _ _ ih => exact Nat.succ_le_succ ih
  | gen _ _ _ ih => simpa only [rightLen,lenClose] using ih
  | @inst _ _ b _ _ _ _ _ ih => exact Nat.le_trans ih (lenOpen b)

theorem deep (i : Reduced (r+1) Γ ident t q) (v : Reduced (r+1) Γ (.lam u) t p)
    (c : Clean (.scope 0) Γ) (ar : r ≤ arity u) : Frame r t := by
  generalize e : ident = w at i
  induction i generalizing p with
  | var | app => cases e
  | @lam a _ _ b _ ca _ d =>
    cases e
    obtain ⟨_,body⟩ := bodyAt v
    have h := Nat.le_trans ar (arityLE body)
    obtain ⟨l,f⟩ := Feed.bound (Feed.start (i := 0)) d.forget (a := a) rfl
    refine ⟨?_,l⟩
    rcases terminal ca with z | ⟨x,z⟩
    · exact .inr z
    · have m := (f x z).2
      exact .inl (by omega)
  | gen _ cost d ih =>
    obtain ⟨_,v'⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true cost).2
    exact (Frame.close (ih v' c e)).1
  | inst h =>
    cases e
    exact (noOpenLambda h).elim

/-- Count the lambdas after the first. The body may use its first argument. -/
theorem arityBound (d : Joint n dup ident (.lam t)) : arity t + 2 ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  have le : n ≤ arity t + 1 := by omega
  obtain ⟨Γ,a,_,c,f,i,v⟩ := d
  obtain ⟨_,g⟩ := normalize (f.mono le) c
  obtain ⟨_,l⟩ := normalize (i.mono le) c
  obtain ⟨_,r⟩ := normalize (v.mono le) c
  obtain ⟨_,body⟩ := bodyAt g
  exact (deep l r (pruneClean c) (Nat.le_refl _)).noSelf rfl body.forget

def endo (a : Ty) := Ty.arr a a

def tower : Nat → Ty → Ty
  | 0, a => a
  | j+1, a => endo (tower j a)

theorem towerClosed (j : Nat) (ca : Closed a) : Closed (tower j a) := by
  induction j with
  | zero => exact ca
  | succ j ih => exact ⟨ih,ih⟩

theorem expandTower (h : Deriv n Γ f (tower j a)) (c : Clean (.scope 0) Γ) (ca : Closed a) :
    Deriv n Γ (expand j f) (tower j a) := by
  induction j generalizing Γ f with
  | zero => exact h
  | succ j ih =>
    have d : Deriv n (tower j a :: Γ) (.app f.shift (.var 0)) (tower j a) :=
      .app (a := tower j a) (h.shift c) (.var rfl)
    have e := towerClosed j ca
    exact .lam e (ih d (by simp [Clean,e]; exact c))

theorem expanded (n j : Nat) (ca : Closed a) : Deriv n [] (eta j) (tower (j+1) a) := by
  have e := towerClosed j ca
  exact .lam e (expandTower (.var rfl) (by simp [Clean,e]) ca)

theorem towerClose (j : Nat) (a : Ty) : (tower j a).close x d = tower j (a.close x d) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [tower,endo,close,ih]

theorem towerOpen (j : Nat) (a : Ty) : openAt u d (tower j a) = tower j (openAt u d a) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [tower,endo,openAt,ih]

theorem towerLevel (j : Nat) : (tower j (.ref 0)).level 0 = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tower,endo,level,ih,forkCost]

theorem oneMore (j : Nat) : tower j (endo a) = tower (j+1) a := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg endo ih

def scheme (j : Nat) := Ty.all (tower (j+2) (.ref 0))

theorem quantify (d : Deriv n [] t (tower (j+2) (.atom 0))) : Deriv n [] t (scheme j) := by
  have g : Clean (.fresh 0) [] := by simp [Clean]
  simpa [scheme,towerClose,close] using Deriv.gen g d

theorem specialize (le : j+3 ≤ n) (d : Deriv n Γ t (scheme j)) (c : Closed a) :
    Deriv n Γ t (tower (j+2) a) := by
  have h : (tower (j+2) (.ref 0)).level 0 ≤ n := by rw [towerLevel]; exact le
  simpa [towerOpen,openAt] using Deriv.inst d h c

theorem entries (n j : Nat) :
    Deriv n [] ident (scheme j) ∧ Deriv n [] (eta j).discard (scheme j) := by
  have c : Closed (.atom 0) := True.intro
  have g : Clean (.scope 0) [] := by simp [Clean]
  have a := towerClosed (j+1) c
  exact ⟨quantify (.lam a (.var rfl)),quantify (.lam a ((expanded n j c).shift g))⟩

theorem together (le : j+3 ≤ n) : Joint n dup ident (eta j).discard := by
  have c : Closed (.atom 0) := True.intro
  have g : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨i,v⟩ := entries n j
  have x : Deriv n [scheme j] (.var 0) (scheme j) := .var rfl
  have f := specialize le x (a := endo (.atom 0)) ⟨c,c⟩
  rw [oneMore] at f
  exact ⟨[],scheme j,_,g,.lam (i.closed g) (.app f (specialize le x c)),i,v⟩

theorem etaCriterion (n j : Nat) : Joint n dup ident (eta j).discard ↔ j+3 ≤ n := by
  refine ⟨fun h => ?_,together⟩
  have bound := arityBound h
  simpa only [shift,arityRen,eta,arity,expandArity j (.var 0) rfl] using bound

/-- With k trailing arguments, the two calls can separate at order k+2.
Before then the number of matching arguments decides membership. -/
theorem etaSwitch (pos : 2 ≤ n) (k j : Nat) :
    Typable n (test k dup ident (eta j).discard) ↔ k+2 ≤ n ∨ j+3 ≤ n := by
  by_cases high : k+2 ≤ n
  · have i : Typable n ident := ⟨[],_,by simp [Clean],projectionType 0 n⟩
    have e : Typable n (eta j) :=
      ⟨[],_,by simp [Clean],expanded n j (a := .atom 0) True.intro⟩
    rw [independent high,dupDiscard]
    exact iff_of_true ⟨i,pos,e⟩ (.inl high)
  · rw [Uniform.criterion pos (by omega),etaCriterion,or_iff_right high]

theorem etaControls :
    ¬ Typable 2 (test 3 dup ident (eta 0).discard) ∧
    Typable 3 (test 3 dup ident (eta 0).discard) ∧
    ¬ Typable 3 (test 3 dup ident (eta 1).discard) ∧
    Typable 4 (test 3 dup ident (eta 1).discard) ∧
    Typable 3 (test 1 dup ident (eta 2).discard) := by
  simp [etaSwitch (n := 2) (by decide),etaSwitch (n := 3) (by decide),
    etaSwitch (n := 4) (by decide)]

end FrontierResearch.Tail
