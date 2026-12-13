import FrontierResearch.FixedSlots
import FrontierResearch.BatchReplay

namespace FrontierResearch.Fixed
open Ty Batch

def Protected (xs : List Nat) (σ : Nat → Ty) :=
  ∀ i ∈ xs, ∀ j ∈ xs, depth j (σ i) = 0

/-- No redirect can mention a reserved key. Since every binder is used,
every redirect's free keys are already visible in the result. -/
theorem fill (pos : 1 ≤ n) (p : Opens n a b j) (c : Closed a) (h : Trim n a)
    (z : b.leading = 0) (e : a.leading = j)
    (nd : xs.Nodup) (l : a.leading ≤ xs.length) (f : Away xs a) (fb : Away xs b) :
    ∃ σ, Proper n σ ∧ (∀ i y, depth y b = 0 → depth y (σ i) = 0) ∧
      supply xs σ (view xs a) = b := by
  induction p generalizing xs with
  | @nil a =>
    have u : Trim n (.all (.ref 0)) := ⟨⟨by decide,pos⟩,True.intro⟩
    refine ⟨fun _ => .all (.ref 0),fun _ => ⟨Nat.zero_lt_one,u⟩,fun _ _ _ => rfl,?_⟩
    rw [viewFlat _ z,supplySilent f]
  | @step u t b j _ cu mu p ih =>
    cases xs with
    | nil => simp [leading] at l
    | cons i xs =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      have cc := scopeOpen (d := 0) c cu
      have tr := h.2.openAt (d := 0) cu mu
      have len : (openAt u 0 t).leading = t.leading := by
        by_cases r : t = .ref 0
        · subst t
          have le := openCount p tr
          rw [z] at le
          have ej : 0 = j := Nat.succ.inj e
          rw [← ej] at le
          exact Nat.eq_zero_of_le_zero le
        · exact leadingOpen h.2 r
      have fr : Away xs (openAt u 0 t) := by
        intro x m
        exact openingsMiss p (fb _ (List.mem_cons_of_mem _ m))
      obtain ⟨σ,g,r,s⟩ := ih cc tr z (len.trans (Nat.succ.inj e)) nd
        (by rw [len]; exact Nat.le_of_succ_le_succ l) fr (fun _ m => fb _ (List.mem_cons_of_mem _ m))
      refine ⟨put σ i u,g.put cu mu,?_,?_⟩
      · intro k y m
        rw [put]
        split
        · exact replacementVisible t h.1.1 (openingsMiss p m)
        · exact r k y m
      · rw [supply,view,put]
        simp only [if_true,look]
        rw [distribute c cu mu (f _ List.mem_cons_self) ne len]
        have same : ∀ k ∈ xs, put σ i u k = σ k := by
          intro k m
          exact if_neg (show i ≠ k by intro eq; subst k; contradiction)
        exact (supplySame _ same).trans s

theorem depthReplace (a : Ty) (ne : i ≠ j) (h : depth j u = 0) :
    depth j (replace i u a) = depth j a := by
  induction a with
  | atom x =>
    by_cases e : i = x
    · subst x
      rw [replaceHit,h,depth,if_neg (Ne.symm ne)]
    · simp [replace,sub,put,e]
  | ref => rfl
  | arr a b l r =>
    change forkCost (depth j (replace i u a)) (depth j (replace i u b)) = _
    rw [l,r]; rfl
  | all _ ih => exact ih

theorem packReplace (a : Ty) (ne : i ∉ xs) (f : Away xs u) :
    replace i u (pack xs a) = pack xs (replace i u a) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at ne
    have fr := f j List.mem_cons_self
    specialize ih ne.2 (fun _ m => f _ (List.mem_cons_of_mem _ m))
    rw [pack,pack,bindKey,bindKey,← ih,depthReplace _ ne.1 fr]
    split
    · rfl
    · exact congrArg Ty.all (replaceBind _ ne.1 (Nat.le_of_eq fr))

/-- A full batch is legal even if some private inputs were never used.
No trimming hypothesis on the observed channel values is needed. -/
theorem deliver (d : Deriv n Γ t (pack xs a)) (c : Closed a)
    (nd : xs.Nodup) (cost : ∀ i ∈ xs, depth i a ≤ n)
    (f : Protected xs σ) (good : ∀ i ∈ xs, Closed (σ i)) :
    Deriv n Γ t (supply xs σ a) := by
  induction xs generalizing a with
  | nil => exact d
  | cons i xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have ci := good i List.mem_cons_self
    have fr : Away xs (σ i) := fun _ m => f _ List.mem_cons_self _ (List.mem_cons_of_mem _ m)
    rw [supply]
    apply ih _ (replaceScope c ci) nd
    · intro j m
      have neq : i ≠ j := by intro e; subst j; contradiction
      rw [depthReplace _ neq (fr j m)]
      exact cost _ (List.mem_cons_of_mem _ m)
    · exact fun _ u _ v => f _ (List.mem_cons_of_mem _ u) _ (List.mem_cons_of_mem _ v)
    · exact fun _ m => good _ (List.mem_cons_of_mem _ m)
    · rw [← packReplace _ ne fr]
      rw [pack,bindKey] at d
      split at d
      · rename_i z
        rw [replaceMiss (Nat.le_of_eq z)]
        exact d
      · have cp := packClosed xs c
        have le : ((pack xs a).close i 0).level 0 ≤ n := by
          rw [levelClose cp,depthPack _ ne]
          exact cost _ List.mem_cons_self
        have s := Deriv.inst d le ci
        rw [betaClose cp] at s
        exact s

theorem putBack (d : Deriv n Γ t a) (f : ∀ i ∈ xs, Clean (.fresh i) Γ) :
    Deriv n Γ t (pack xs a) := by
  induction xs with
  | nil => exact d
  | cons i xs ih =>
    specialize ih (fun _ m => f _ (List.mem_cons_of_mem _ m))
    rw [pack,bindKey]
    split
    · exact ih
    · exact .gen (f i List.mem_cons_self) ih

/-- A receiver can always expose every leading binder of a result,
including a value obtained by relaying an earlier polymorphic one. -/
theorem enter (d : Reduced n Γ t a flag) (c : Clean (.scope 0) Γ)
    (h : TrimEnv n Γ) (xs : List Nat) :
    ∃ flag', Reduced n Γ t (view xs a) flag' := by
  induction xs generalizing a flag with
  | nil => exact ⟨_,d⟩
  | cons i xs ih =>
    cases a with
    | all b =>
      have l := (d.trim h).1.2
      obtain ⟨_,e⟩ := d.elim (u := .atom i) c l True.intro True.intro
      exact ih e
    | _ => exact ih d

theorem closedZero (p : Closes n Γ a b 0) : a = b := by
  cases p
  rfl

/-- One fixed receiver allocation suffices before inspecting the
syntax rule. A later caller may allocate any sufficiently fresh vector. -/
theorem dispatch (pos : 1 ≤ n) (d : Reduced n Γ t b flag)
    (c : Clean (.scope 0) Γ) (h : TrimEnv n Γ)
    (dys : ys.Nodup) (ly : ys.length = blockLimit n) (fy : Away ys b) :
    ∃ a, Core n Γ t a ∧ b = pack ys (view ys b) ∧ (view ys b).leading = 0 ∧
      Opens n a (view ys b) a.leading ∧
      ∀ xs : List Nat, xs.Nodup → xs.length = blockLimit n → Away xs a →
        Away xs (view ys b) →
        a = pack xs (view xs a) ∧ (view xs a).leading = 0 ∧
        (∀ i ∈ xs, depth i (view xs a) ≤ n) ∧
        ∃ σ, Proper n σ ∧ Protected xs σ ∧ supply xs σ (view xs a) = view ys b := by
  have tb := d.trim h
  have cb := d.forget.closed c
  have le : b.leading ≤ ys.length := ly.symm ▸ leadingBound tb
  have z := viewFlatEnd le
  obtain ⟨_,dv⟩ := enter d c h ys
  obtain ⟨a,r,k,o,p,q,_,_⟩ := fullBlock dv c h
  rw [z] at q
  have eq := closedZero q
  subst r
  refine ⟨a,k,(readView dys tb cb fy le).symm,o,p,?_⟩
  intro xs nd len f fr
  have ca := k.reduced.forget.closed c
  have ta := k.reduced.trim h
  have l : a.leading ≤ xs.length := len.symm ▸ leadingBound ta
  obtain ⟨σ,g,vis,s⟩ := fill pos p ca ta z rfl nd l f fr
  exact ⟨(readView nd ta ca f l).symm,viewFlatEnd l,viewCost nd ta ca f,
    σ,g,fun i _ j m => vis i j (fr j m),s⟩

/-- Inversion only needs the messages to agree. Silent slots do not
require the corresponding name to be free or a canonical presentation. -/
theorem dispatchBack (k : Core n Γ t (pack xs a)) (c : Closed a)
    (nd : xs.Nodup) (cost : ∀ i ∈ xs, depth i a ≤ n) (f : Protected xs σ)
    (good : ∀ i ∈ xs, Closed (σ i)) (fr : ∀ i ∈ ys, Clean (.fresh i) Γ) :
    Deriv n Γ t (pack ys (supply xs σ a)) :=
  putBack (deliver k.reduced.forget c nd cost f good) fr

end FrontierResearch.Fixed
