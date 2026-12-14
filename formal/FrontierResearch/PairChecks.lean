import FrontierResearch.PairCopies

namespace FrontierResearch.Pair
open Term Word Difference Switch Hide ManyCalls

/-- Without extra schemes the site of any step is a beta redex,
even if the actual action only copies to selected uses. -/
theorem siteOf (p : Opaque.Step c (fun _ => False) t u) : ∃ q v, Beta t q v := by
  induction p with
  | beta | select => exact ⟨_,_,.root⟩
  | applyRule h => contradiction
  | under _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.body e⟩
  | fn _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.fn e⟩
  | arg _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.arg e⟩

theorem alone (a : Fin d → Fin h) (r k : Nat) : ∃ A, Ready 1 (h+d+r) k (block r a) A := by
  obtain ⟨A,x,_⟩ := prepare (n := 1) (k := k) (by decide) (wider a r) (wider a r)
    (.inr ((agree a a).mpr rfl))
  exact ⟨A,x⟩

/-- Even the first partial substitution loses every mismatch. -/
theorem lost (p : Opaque.Step c (fun _ => False) (program r k a b) u) :
    Typable 1 u := by
  have x := (blockForm r a).1
  have y := (blockForm r b).1
  obtain ⟨_,v⟩ := alone a r k
  obtain ⟨_,w⟩ := alone b r k
  obtain ⟨_,_,_,root⟩ := singleRoot r k a b
  rcases Opaque.split p with ⟨_,e,rfl⟩ | ⟨_,_,e,t,rfl⟩ | ⟨_,z,_⟩ |
    ⟨_,z,_⟩ | ⟨_,_,_,_,z,_⟩
  · cases e; exact after v w x y
  · cases e; exact copies v w x y t
  · obtain ⟨_,_,g⟩ := siteOf z
    cases (root (.fn g)).1
  · exact (Opaque.noProjection z).elim
  · contradiction

theorem oneStep (p : Beta (program r k a b) loc u) : Typable 1 u := by
  obtain ⟨_,_,_,root⟩ := singleRoot r k a b
  have e := (root p).1
  subst loc
  cases p
  exact lost (r := r) (k := k) (a := a) (b := b) (c := false) .beta

theorem empty (pos : 1 ≤ n) (r k : Nat) (a b : Fin 0 → Fin h) :
    Typable n (program r k a b) :=
  (padded pos r k a b).mpr (.inr (funext fun i => Fin.elim0 i))

theorem oneChoice (pos : 1 ≤ n) (r k : Nat) (a b : Fin d → Fin 1) :
    Typable n (program r k a b) :=
  (padded pos r k a b).mpr (.inr (funext fun _ => Subsingleton.elim _ _))

def zeroes (_ : Fin 2) : Fin 2 := 0
def turn (i : Fin 2) : Fin 2 := i

theorem control (r : Nat) :
    Typable 2 (program r 1 zeroes zeroes) ∧
    ¬ Typable 2 (program r 1 zeroes turn) ∧ Typable 3 (program r 1 zeroes turn) ∧
    ∃ u, Beta (program r 1 zeroes turn) [] u ∧ Typable 1 u := by
  obtain ⟨_,t,s,_⟩ := singleRoot r 1 zeroes turn
  refine ⟨(padded (by decide) ..).mpr (.inr rfl),?_,
    (padded (by decide) ..).mpr (.inl (by decide)),t,s,oneStep s⟩
  intro p
  have e := ((padded (by decide) ..).mp p).resolve_left (by decide)
  have q : (0 : Fin 2) = 1 := congrFun e 1
  contradiction

end FrontierResearch.Pair
