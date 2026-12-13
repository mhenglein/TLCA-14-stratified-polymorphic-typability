import FrontierResearch.Hidden

namespace FrontierResearch.Binding
open FrontierResearch Term

/-- `ViewAt` is the underlying labelled constructor observation.  The depth
is the number of binders surrounding the two terms.  Thus an index below `d`
is bound, and an index at least `d` is a free address. -/
inductive ViewAt {α : Type} (f : Nat → α) : Nat → Term → Term → Prop where
  | free {d i} (h : d ≤ i) : ViewAt f d (.var i) (.var i)
  | bound {d i j} (hi : i < d) (hj : j < d) (e : f i = f j) :
      ViewAt f d (.var i) (.var j)
  | lam {d a b} : ViewAt f (d + 1) a b → ViewAt f d (.lam a) (.lam b)
  | app {d a b c e} : ViewAt f d a b → ViewAt f d c e →
      ViewAt f d (.app a c) (.app b e)

/-!
The summary used for one binder.  A zero- or one-use binder is observed only
by its count.  Once a binder is used at least twice, its complete occurrence
address list is observed, which records its co-reference class exactly.
-/
inductive UseSummary where
  | count (n : Nat)
  | addresses (paths : List (List Side))

def summarize (paths : List (List Side)) : UseSummary :=
  if paths.length ≤ 1 then .count paths.length else .addresses paths

def UseView (a b : List (List Side)) : Prop := summarize a = summarize b

/-! Binder summaries are checked recursively at each individual binder. -/
def BinderView : Term → Term → Prop
  | .var _, .var _ => True
  | .lam a, .lam b =>
      UseView (Silent.Uses 0 a) (Silent.Uses 0 b) ∧ BinderView a b
  | .app a c, .app b d => BinderView a b ∧ BinderView c d
  | _, _ => False

/-! All de Bruijn variable occurrence addresses at the current root. -/
def CountView (a b : Term) : Prop :=
  ∀ i, Silent.Uses i a = Silent.Uses i b

/-!
The full structural view consists of labels, all variable counts, and the
per-binder summaries above.  The latter forgets only addresses of singleton
classes, which is exactly what permits the two single-use binders in the
swapped witness to remain indistinguishable.
-/
def View {α : Type} (f : Nat → α) (a b : Term) : Prop :=
  ViewAt f 0 a b ∧ CountView a b ∧ BinderView a b

namespace View

theorem mono {α : Type} {f : Nat → α} {d k : Nat} (hdk : d ≤ k)
    {a b : Term} : ViewAt f d a b → ViewAt f k a b := by
  intro h
  induction h generalizing k with
  | @free d i hdi =>
      by_cases hki : k ≤ i
      · exact ViewAt.free hki
      · exact ViewAt.bound (Nat.lt_of_not_ge hki) (Nat.lt_of_not_ge hki) rfl
  | @bound d i j hi hj e =>
      exact ViewAt.bound (Nat.lt_of_lt_of_le hi hdk)
        (Nat.lt_of_lt_of_le hj hdk) e
  | lam h ih =>
      exact ViewAt.lam (ih (Nat.succ_le_succ hdk))
  | app h₁ h₂ ih₁ ih₂ =>
      exact ViewAt.app (ih₁ hdk) (ih₂ hdk)

theorem atRefl {α : Type} (f : Nat → α) (d : Nat) (a : Term) :
    ViewAt f d a a := by
  induction a generalizing d with
  | var i =>
      by_cases h : d ≤ i
      · exact ViewAt.free h
      · exact ViewAt.bound (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge h) rfl
  | lam a ih =>
      exact ViewAt.lam (ih (d := d + 1))
  | app a b iha ihb =>
      exact ViewAt.app (iha (d := d)) (ihb (d := d))

theorem usesPathsEq {α : Type} {f : Nat → α} {d i : Nat}
    {a b : Term} (h : ViewAt f d a b) (di : d ≤ i) :
    Silent.Uses i a = Silent.Uses i b := by
  induction h generalizing i with
  | @free d j hji =>
      by_cases e : i = j
      · subst j
        simp [Silent.Uses]
      · simp [Silent.Uses, e]
  | @bound d j k hj hk e =>
      have ej : i ≠ j := by omega
      have ek : i ≠ k := by omega
      simp [Silent.Uses, ej, ek]
  | lam h ih =>
      simp only [Silent.Uses]
      rw [ih (i := i + 1) (by omega)]
  | app h k ih hk =>
      simp only [Silent.Uses]
      rw [ih (i := i) di, hk (i := i) di]

theorem binderRefl : ∀ a : Term, BinderView a a := by
  intro a
  induction a with
  | var i => trivial
  | lam a ih => exact ⟨rfl, ih⟩
  | app a b iha ihb => exact ⟨iha, ihb⟩

theorem refl {α : Type} (f : Nat → α) (a : Term) : View f a a := by
  exact ⟨atRefl f 0 a, fun _ => rfl, binderRefl a⟩

theorem lam {α : Type} {f : Nat → α} {a b : Term} (h : View f a b) :
    View f (.lam a) (.lam b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ViewAt.lam (mono (d := 0) (k := 1) (by omega) h.1)
  · intro i
    simpa [Silent.Uses] using
      congrArg (List.map (List.cons Side.body)) (h.2.1 i.succ)
  · change UseView (Silent.Uses 0 a) (Silent.Uses 0 b) ∧ BinderView a b
    exact ⟨congrArg summarize (h.2.1 0), h.2.2⟩

theorem app {α : Type} {f : Nat → α} {a b c d : Term}
    (h : View f a b) (k : View f c d) :
    View f (.app a c) (.app b d) := by
  refine ⟨ViewAt.app h.1 k.1, ?_, ?_⟩
  · intro i
    simp only [Silent.Uses]
    rw [h.2.1 i, k.2.1 i]
  · exact ⟨h.2.2, k.2.2⟩

theorem atEq {α : Type} {f : Nat → α} {d : Nat} {a b : Term}
    (h : ViewAt f d a b)
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) : a = b := by
  induction h with
  | free => rfl
  | @bound d i j hi hj e =>
      have : i = j := inj e
      cases this
      rfl
  | lam h ih => exact congrArg Term.lam ih
  | app h k ih hk => cases ih; cases hk; rfl

theorem eq {α : Type} {f : Nat → α} {a b : Term} (h : View f a b)
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) : a = b :=
  atEq h.1 inj

theorem atShape {α : Type} {f : Nat → α} {d : Nat} {a b : Term}
    (h : ViewAt f d a b) : Silent.Shape a b := by
  induction h with
  | free => trivial
  | bound => trivial
  | lam h ih => exact ih
  | app h k ih hk => exact ⟨ih, hk⟩

theorem shape {α : Type} {f : Nat → α} {a b : Term} (h : View f a b) :
    Silent.Shape a b := by
  exact atShape h.1

theorem swapped {α : Type} {f : Nat → α} {i j : Nat}
    (lt : i < j) (e : f i = f j) :
    View f (wrap (j + 1) (.app (.var i) (.var j)))
      (wrap (j + 1) (.app (.var j) (.var i))) := by
  let u : Term := .app (.var i) (.var j)
  let v : Term := .app (.var j) (.var i)
  have goRaw : ∀ (d k : Nat), j < d + k →
      ViewAt f d (wrap k u) (wrap k v) := by
    intro d k hk
    induction k generalizing d with
    | zero =>
        simp only [wrap]
        exact ViewAt.app
          (ViewAt.bound (by omega) (by omega) e)
          (ViewAt.bound (by omega) (by omega) e.symm)
    | succ k ih =>
        simp only [wrap]
        exact ViewAt.lam (ih (d := d + 1) (by omega))
  have usesWrap : ∀ (d k : Nat), j < d + k →
      Silent.Uses d (wrap k u) = [] ∧ Silent.Uses d (wrap k v) = [] := by
    intro d k hk
    induction k generalizing d with
    | zero =>
        have di : d ≠ i := by omega
        have dj : d ≠ j := by omega
        simp [wrap, u, v, Silent.Uses, di, dj]
    | succ k ih =>
        obtain ⟨hu, hv⟩ := ih (d := d + 1) (by omega)
        simp only [wrap, Silent.Uses]
        simp [hu, hv]
  have useLen : ∀ (d k : Nat),
      (Silent.Uses d (wrap k u)).length =
        (Silent.Uses d (wrap k v)).length := by
    intro d k
    induction k generalizing d with
    | zero =>
        simp [wrap, u, v, Silent.Uses, Nat.add_comm]
    | succ k ih =>
        simp only [wrap, Silent.Uses, List.length_map]
        exact ih (d := d + 1)
  have atMost : ∀ (p q : Nat), p ≠ q → ∀ (d k : Nat),
      (Silent.Uses d (wrap k (.app (.var p) (.var q)))).length ≤ 1 := by
    intro p q hpq d k
    induction k generalizing d with
    | zero =>
        by_cases ep : d = p
        · subst d
          by_cases eq : p = q
          · exact (hpq eq).elim
          · simp [wrap, Silent.Uses, eq]
        · by_cases eq : d = q
          · subst d
            have eq' : q ≠ p := by
              intro h
              exact hpq h.symm
            simp [wrap, Silent.Uses, eq']
          · simp [wrap, Silent.Uses, ep, eq]
    | succ k ih =>
        simp only [wrap, Silent.Uses, List.length_map]
        exact ih (d := d + 1)
  have useViewZero : ∀ k, UseView (Silent.Uses 0 (wrap k u))
      (Silent.Uses 0 (wrap k v)) := by
    intro k
    have hu : (Silent.Uses 0 (wrap k u)).length ≤ 1 := by
      simpa [u] using atMost i j (by omega) 0 k
    have hv : (Silent.Uses 0 (wrap k v)).length ≤ 1 := by
      simpa [v] using atMost j i (by omega) 0 k
    have he := useLen 0 k
    unfold UseView
    simp only [summarize, if_pos hu, if_pos hv]
    exact congrArg UseSummary.count he
  have binderWrap : ∀ k,
      BinderView (wrap k u) (wrap k v) := by
    intro k
    induction k with
    | zero =>
        simp [wrap, BinderView, u, v]
    | succ k ih =>
        simp only [wrap, BinderView]
        exact ⟨useViewZero k, ih⟩
  refine ⟨?_, ?_, ?_⟩
  · exact goRaw 0 (j + 1) (by omega)
  · intro d
    have h := usesWrap d (j + 1) (by omega)
    exact h.1.trans h.2.symm
  · exact binderWrap (j + 1)

end View
end FrontierResearch.Binding
