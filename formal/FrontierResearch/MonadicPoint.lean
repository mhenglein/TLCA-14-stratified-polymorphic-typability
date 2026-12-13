import FrontierResearch.MonadicProfile

namespace FrontierResearch.Monadic
open Term Binding Word

/-- Number nodes from one in preorder. Zero marks no point. -/
def mark : Term → Nat → Tree Bool
  | .var i, j => .var (j == 1) i
  | .lam t, j => .lam (j == 1) (mark t (j-1))
  | .app f x, j => .app (j == 1) (mark f (j-1)) (mark x (j-1-size f))

theorem markTerm (t : Term) (j : Nat) : (mark t j).term = t := by
  induction t generalizing j <;> simp_all [mark,Tree.term]

theorem over (e : size t < j) : mark t j = mark t 0 := by
  induction t generalizing j with
  | var i =>
    rw [size] at e
    simp [mark,show j ≠ 1 by omega]
  | lam t ih =>
    rw [size] at e
    simp [mark,show j ≠ 1 by omega,ih (j := j-1) (by omega)]
  | app f x l r =>
    rw [size] at e
    simp [mark,show j ≠ 1 by omega,l (j := j-1) (by omega),
      r (j := j-1-size f) (by omega)]

/-- Each question sees the whole state. Its output is available at
every position as well as on the unmarked state. -/
def Answers (qs : List (Tree Bool → Prop)) (t u : Term) :=
  ∀ j, ∀ q ∈ qs, q (mark t j) ↔ q (mark u j)

theorem together {qs : List (Tree Bool → Prop)} (ok : ∀ q ∈ qs, Query q) :
    ∃ β : Type, Small β ∧ ∃ s : Tree Bool → β, ∀ ⦃t u⦄, Match s t u →
      ∀ q ∈ qs, q t ↔ q u := by
  induction qs with
  | nil => exact ⟨Bool,booleans,fun _ => false,fun _ _ _ _ e => by cases e⟩
  | cons p qs ih =>
    obtain ⟨β,b,s,k⟩ := profile (ok p List.mem_cons_self) booleans
    obtain ⟨γ,c,v,w⟩ := ih (fun q e => ok q (List.mem_cons_of_mem _ e))
    refine ⟨_,product b c,fun t => (s t,v t),?_⟩
    intro t u m q e
    rcases List.mem_cons.mp e with rfl | e
    · exact k (refineMatch (fun _ _ a => congrArg Prod.fst a) m)
    · exact w (refineMatch (fun _ _ a => congrArg Prod.snd a) m) q e

/-- A sufficient relation for preserving answers. It is not necessary
to assume that the answers themselves are compositional. -/
inductive Replace (s : Tree Bool → β) : Term → Term → Prop where
  | var : Replace s (.var i) (.var i)
  | lam : Replace s t u → Replace s (.lam t) (.lam u)
  | app : Replace s f g → Replace s x y → Replace s (.app f x) (.app g y)
  | piece : Scoped 0 t → Scoped 0 u → size t = size u →
      (∀ j, s (mark t j) = s (mark u j)) → Replace s t u

theorem compatible (s : Tree Bool → β) : Compatible (Replace s) := by
  refine ⟨?_,fun r => .lam r,fun p q => .app p q⟩
  intro t
  induction t with
  | var => exact .var
  | lam _ h => exact .lam h
  | app _ _ l r => exact .app l r

theorem marked (r : Replace s t u) :
    size t = size u ∧ ∀ j, Match s (mark t j) (mark u j) := by
  induction r with
  | var => exact ⟨rfl,fun _ => .same⟩
  | lam _ ih => exact ⟨by rw [size,size,ih.1],fun j => .lam (ih.2 _)⟩
  | app _ _ l r =>
    refine ⟨by rw [size,size,l.1,r.1],?_⟩
    intro j
    rw [mark,mark,l.1]
    exact .app (l.2 _) (r.2 _)
  | piece x y e h =>
    exact ⟨e,fun j => .piece (by rwa [markTerm]) (by rwa [markTerm]) (h j)⟩

theorem strengthen {R S : Term → Term → Prop} (refines : ∀ t u, R t u → S t u)
    (obs : Determines S n) : Determines R n := by
  obtain ⟨p,ok,resp⟩ := obs
  refine ⟨p,ok,?_⟩
  intro a b x y tests
  apply resp a b x y
  intro ctx
  obtain ⟨J,w,h,g⟩ := tests ctx
  exact ⟨J,w,h,fun _ _ e => refines _ _ (g e)⟩

end FrontierResearch.Monadic
