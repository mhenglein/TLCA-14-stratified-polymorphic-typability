import FrontierResearch.InheritWalk

namespace FrontierResearch.Inherit
open Term Uniform Hide Switch

/-- The two sites belong to the same f. The right one sits below
a further lambda and cannot be reached by the exchange of C068. -/
def fork (x y : Term) :=
  Term.app (.app (.var 1) (.app (.var 0) x)) (.lam (.app (.var 1) y))

theorem paths (x y : Term) :
    Walk 1 (.lam (fork x y)) x ∧ Walk 1 (.lam (fork x y)) y :=
  ⟨.enter .nil (.fn (.arg .here)) (.finish .nil),
   .enter .nil (.arg (.body .here)) (.finish .nil)⟩

theorem mixed (k : Nat) (pos : 2 ≤ n) :
    Typable n (.app dup ident) ∧ Typable n (.app dup (constant (k+1))) ∧
    (∀ u v, (u = ident ∨ u = constant (k+1)) → (v = ident ∨ v = constant (k+1)) →
      Typable 0 (.app u v)) ∧
    ¬ Typable n (.app dup (.lam (fork ident (constant (k+1))))) := by
  have h := paths ident (constant (k+1))
  exact ⟨(identityDup _).mpr pos,(constantDup _ _).mpr pos,allFour _,conflict .here h.1 h.2 _⟩

/-- With the identity receiver the very same two sites are harmless. -/
theorem noSelf (pos : 1 ≤ n) :
    Typable n (.app ident (.lam (fork ident (constant 1)))) := by
  have h : Normal 1 (.lam (fork ident (constant 1))) :=
    .lam (.head (.app (.app (.var (by decide)) (.head (.app (.var (by decide))
      (.lam (.head (.var (by decide))))))) (.lam (.head (.app (.var (by decide))
      (.lam (.lam (.lam (.head (.var (by decide)))))))))))
  obtain ⟨Γ,a,c,v⟩ := monotone pos (normalOne h)
  exact ⟨Γ,a,c,.app (.lam (v.closed c) (.var rfl)) v⟩

/-- An equal-site comparison can pass for every length although
the original operand is too deep. -/
theorem insufficient :
    Walk 1 (DomainChain.fold 0 1) ident ∧
    (∀ k, Typable 2 (test k dup ident ident)) ∧
    ¬ Typable 2 (.app dup (DomainChain.fold 0 1)) := by
  refine ⟨.enter .nil .here (.finish .nil), fun k =>
    (start ((identityDup _).mpr (Nat.le_refl 2))).build k (Nat.le_refl _),?_⟩
  rw [DomainChain.exact]
  decide

/-- Both inputs can start at the same call and then diverge. -/
theorem nested (k n : Nat) :
    ¬ Typable n (.app dup (.lam (.app (.var 0) (.lam (fork ident (constant (k+1))))))) := by
  have h := paths ident (constant (k+1))
  exact conflict .here (.enter .nil .here h.1) (.enter .nil .here h.2) n

/-- Two sites on nested applications. The outer input mentions f
itself. Both are reopened, with no shift between them. -/
def overlap := Term.app (.var 0) (.app (.var 0) (.var 1))

theorem overlapping (pos : 3 ≤ n) :
    Typable n (.app dup (.lam overlap)) ∧
    Joint n dup (.app (.var 0) (.var 1)) (.var 1) := by
  let X := Ty.atom 0
  let F := Ty.arr X bottom
  let T := Ty.all (.arr (.arr (.ref 0) bottom) bottom)
  have c : Closed bottom := Nat.zero_lt_one
  have cx : Closed X := trivial
  have g : Clean (.scope 0) [bottom] := by simp [Clean,c]
  have f : Deriv n [F,bottom] (.var 0) F := .var rfl
  have v : Deriv n [F,bottom] (.var 1) X := fromLeaf (.var rfl) (by omega) cx
  have r : Deriv n [bottom] (.lam overlap) T :=
    .gen (x := 0) (a := .arr F bottom) (by intro a e; simp at e; subst a; trivial)
      (.lam (a := F) ⟨cx,c⟩ (.app f (fromLeaf (.app f v) (by omega) cx)))
  have p : Deriv n [T] (.var 0) T := .var rfl
  have op {a : Ty} (ca : Closed a) :
      Deriv n [T] (.var 0) (.arr (.arr a bottom) bottom) :=
    .inst (b := .arr (.arr (.ref 0) bottom) bottom) (u := a) p pos ca
  have h : Deriv n [] dup (.arr T bottom) :=
    .lam (r.closed g) (.app (op (a := .arr bottom bottom) ⟨c,c⟩) (op c))
  have d : Typable n (.app dup (.lam overlap)) := ⟨_,_,g,.app (weakenClosed h) r⟩
  exact ⟨d,joint .here .here (.arg .here) (by omega) d⟩

end FrontierResearch.Inherit
