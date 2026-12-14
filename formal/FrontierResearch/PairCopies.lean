import FrontierResearch.PairMetrics
import FrontierResearch.OpaqueBarrier

namespace FrontierResearch.Pair
open Term Ty Difference Switch Hide Word ManyCalls
open Opaque (SomeUses)

theorem untouched (c : Scoped i t) (p : SomeUses i v t u) : False := by
  induction p with
  | hit => exact Nat.lt_irrefl _ c
  | fn _ h | both _ _ h _ => exact h c.1
  | arg _ h => exact h c.2
  | under _ h => exact h c

theorem outside (a : Scoped 0 t) (i : Nat) : Scoped i t :=
  (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp a) (Nat.zero_le i))

theorem headOnly (a : Scoped 0 u) (p : SomeUses 1 v (.app f u) t) :
    ∃ g, SomeUses 1 v f g ∧ t = .app g u := by
  cases p with
  | fn h => exact ⟨_,h,rfl⟩
  | arg h | both _ h => exact (untouched (outside a 1) h).elim

theorem passive (a : Scoped 0 u)
    (p : SomeUses 1 v (.app (.var 0) (.app (.var 1) u)) t) :
    t = .app (.var 0) (.app v u) := by
  cases p with
  | fn h | both h _ => cases h
  | arg h =>
    obtain ⟨_,z,rfl⟩ := headOnly a h
    cases z; rfl

theorem lead (p : SomeUses 1 v (trail k f) t) :
    ∃ g, SomeUses 1 v f g ∧ t = trail k g := by
  induction k generalizing f with
  | zero => exact ⟨_,p,rfl⟩
  | succ k ih =>
    obtain ⟨_,q,rfl⟩ := ih p
    obtain ⟨_,z,rfl⟩ := headOnly (u := ident) Nat.zero_lt_one q
    exact ⟨_,z,rfl⟩

theorem finalHead (p : SomeUses 1 v (give m f (fun _ => first k)) t) :
    ∃ g, SomeUses 1 v f g ∧ t = give m g (fun _ => first k) := by
  induction m generalizing f with
  | zero => exact ⟨_,p,rfl⟩
  | succ m ih =>
    obtain ⟨_,q,rfl⟩ := ih p
    obtain ⟨_,z,rfl⟩ := headOnly (Silent.firstScoped _) q
    exact ⟨_,z,rfl⟩

theorem active (a : Scoped 0 u) (p : SomeUses 1 v (read m k (.var 1) u) t) :
    t = read m k v u := by
  obtain ⟨_,x,rfl⟩ := finalHead p
  obtain ⟨_,y,rfl⟩ := lead x
  obtain ⟨_,z,rfl⟩ := headOnly a y
  cases z; rfl

def mixed (m k : Nat) (u v f g : Term) :=
  Term.lam (.app (.app (.var 0) (.app f u)) (read m k g v))

theorem mix (a : Ready n m k u A) (b : Ready n m k v B) (c : Closed C)
    (x : Deriv n [observe k A,C] f (select k A))
    (y : Deriv n [observe k A,C] g (select k B))
    (p : Deriv n [] (first k) C) :
    Typable n (.app (.lam (mixed m k u v f g)) (first k)) :=
  ⟨[],_,by simp [Clean],.app (.lam c
    (.lam a.clean (.app (.app (.var rfl) (a.passive x)) (b.active y)))) p⟩

theorem copies (a : Ready n m k u A) (b : Ready n m k v B)
    (x : Scoped 0 u) (y : Scoped 0 v)
    (p : SomeUses 0 (first k).shift (body m k u v) t) :
    Typable n (.app (.lam t) (first k)) := by
  cases p with
  | under q =>
    simp only [shift,firstRen] at q
    have c := a.first.closed (by simp [Clean])
    have d := b.first.closed (by simp [Clean])
    cases q with
    | fn l =>
      rw [passive x l]
      exact mix a b d (weakenClosed a.first) (.var rfl) b.first
    | arg r =>
      rw [active y r]
      exact mix a b c (.var rfl) (weakenClosed b.first) a.first
    | both l r =>
      rw [passive x l,active y r]
      exact mix a b c (weakenClosed a.first) (weakenClosed b.first) a.first

theorem after (a : Ready n m k u A) (b : Ready n m k v B) (x : Scoped 0 u)
    (y : Scoped 0 v) : Typable n ((body m k u v).subst (single (first k))) := by
  change Typable n (.lam ((Term.app (.app (.var 0) (.app (.var 1) u))
    (read m k (.var 1) v)).subst (replace k)))
  unfold read
  rw [subst,giveMap (fun t => t.subst (replace k)) (fun _ _ => rfl)]
  simp only [Function.comp_def,trailSub,subst,repl,x.keepSub (σ := replace k) (by simp),
    y.keepSub (σ := replace k) (by simp),
    (Silent.firstScoped k).keepSub (σ := replace k) (by simp)]
  exact ⟨[],_,by simp [Clean],.lam a.clean
    (.app (.app (.var rfl) (a.passive (weakenClosed a.first))) (b.active (weakenClosed b.first)))⟩

end FrontierResearch.Pair
