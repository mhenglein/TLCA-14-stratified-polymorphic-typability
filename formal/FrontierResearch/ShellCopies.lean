import FrontierResearch.ShellFailure

namespace FrontierResearch.Shell
open Term Opaque

/-- Every nonempty choice on a delayed link replaces its one leaf. -/
theorem replaced (h : SomeUses i (first k) (delay i j) t) : t = hold j (first k) := by
  induction j generalizing i t with
  | zero => cases h; rfl
  | succ j ih =>
    rw [delay] at h
    cases h with
    | under p =>
      rw [shift,firstRen] at p
      rw [ih p,hold,Term.discard,shift]
      have a := held 0 j (single (first k))
      have z : hold j (first k) = wrap j (first k) :=
        a.symm.trans (substDelay _ _ _ rfl)
      rw [z,wrapRen _ (firstRen k)]

def wrappedType (j k : Nat) := arrows (inner k) j (inner k)
def operatorType (j k : Nat) := Ty.arr (wrappedType j k) (arrows (inner k) k (wrappedType j k))

theorem wrapped (j k) (c : Clean (.scope 0) Γ) :
    Deriv 0 Γ (hold j (first k)) (wrappedType j k) :=
  typeHold j (small k) c (innerClosed k)

theorem delayed (j k) (e : Γ[i]? = some (inner k)) :
    Deriv 0 Γ (delay i j) (wrappedType j k) := by
  induction j generalizing i Γ with
  | zero => exact .var e
  | succ j ih => exact .lam (innerClosed k) (ih (i := i+1) e)

theorem largeType (j k) : Deriv 0 Γ (first k) (operatorType j k) :=
  typeFirst k _ (innerClosed k) ((wrapped j k (Γ := []) (by simp [Clean])).closed (by simp [Clean]))

theorem after (j k) : Typable 0 (.app (first k) (hold j (first k))) :=
  ⟨[],_,by simp [Clean],.app (largeType j k) (wrapped j k (by simp [Clean]))⟩

theorem selection (h : SomeUses 0 (first k).shift (inside j) d) :
    Typable 0 (.app (.lam d) (first k)) := by
  rw [shift,firstRen] at h
  have g : Clean (.scope 0) [] := by simp [Clean]
  have a := innerClosed k
  have b := (largeType (Γ := []) j k).closed g
  cases h with
  | fn x =>
    cases x
    exact ⟨[],_,g,.app (.lam a (.app (largeType j k) (delayed j k (i := 0) rfl))) (small k)⟩
  | arg x =>
    rw [replaced x]
    exact ⟨[],_,g,.app (.lam b (.app (.var (i := 0) rfl)
      (wrapped j k (by simp [Clean,b])))) (largeType j k)⟩
  | both x y =>
    cases x
    rw [replaced y]
    exact ⟨[],_,g,.app (.lam a (.app (largeType j k) (wrapped j k (by simp [Clean,a])))) (small k)⟩

theorem inert (p : Opaque.Step c (fun _ => False) (delay i j) u) : False := by
  induction j generalizing i u with
  | zero => exact Opaque.noVariable p
  | succ j ih =>
    rw [delay] at p
    cases p with
    | under h => exact ih h

theorem passes (p : Opaque.Step c (fun _ => False) (challenge j k) u) : Typable 0 u := by
  rcases Opaque.split p with ⟨_,e,rfl⟩ | ⟨_,_,e,h,rfl⟩ | ⟨_,h,_⟩ |
    ⟨_,h,_⟩ | ⟨_,_,_,_,g,_⟩
  · cases e
    rw [inside,subst,held]
    exact after j k
  · cases e
    exact selection h
  · cases h with
    | under h =>
      rcases Opaque.split h with ⟨_,e,_⟩ | ⟨_,_,e,_⟩ | ⟨_,e,_⟩ | ⟨_,e,_⟩ | ⟨_,_,_,_,g,_⟩
      · cases e
      · cases e
      · exact (Opaque.noVariable e).elim
      · exact (inert e).elim
      · contradiction
  · exact (Opaque.noProjection h).elim
  · contradiction

end FrontierResearch.Shell
