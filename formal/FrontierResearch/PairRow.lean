import FrontierResearch.ManyCallsLimit

namespace FrontierResearch.Pair
open Term Ty Word Difference Switch Hide ManyCalls

/-- Each table is a closed argument, one passive and one active. -/
def read (m k : Nat) (p v : Term) :=
  give m (trail k (.app p v)) (fun _ => first k)

def body (m k : Nat) (u v : Term) :=
  Term.lam (.app (.app (.var 0) (.app (.var 1) u)) (read m k (.var 1) v))

def test (m k : Nat) (u v : Term) :=
  Term.app (.lam (body m k u v)) (first k)

theorem shape (m k : Nat) (a : Scoped 0 u ∧ Final u) (b : Scoped 0 v ∧ Final v) :
    Scoped 0 (test m k u v) ∧ OnlyRoot (test m k u v) ((body m k u v).subst (single (first k))) := by
  have x : Scoped 2 u := (scopedIff _).mpr (Nat.le_trans
    ((scopedIff _).mp a.1) (Nat.zero_le _))
  have y : Scoped 2 v := (scopedIff _).mpr (Nat.le_trans
    ((scopedIff _).mp b.1) (Nat.zero_le _))
  obtain ⟨e,z⟩ := projectionsForm m k (i := 2)
    (closedTrail k (u := .app (.var 1) v) ⟨Nat.lt_succ_self 1,y⟩)
    (normalTrail k (.app .var b.2 rfl) rfl) (flatTrail k rfl)
  exact ⟨⟨⟨⟨Nat.zero_lt_succ _,Nat.lt_succ_self 1,x⟩,e⟩,Silent.firstScoped k⟩,
    onlyBeta (Final.app (.app .var (.app .var a.2 rfl) rfl) z rfl).lam (Silent.firstFinal k)⟩

/-- The row used by the receiver works for every table at that domain.
No common choice of openings inside the two tables is assumed. -/
theorem row (l : n ≤ k+1) (c : Clean (.scope 0) Γ)
    (f : Deriv n Γ (probe m k) (.arr a b)) :
    ∃ ht : Nat → Nat, ∀ g, Fits m g → Deriv n Γ (table m g) a →
      ∀ e ∈ g, ht e.1 = ht e.2 + 1 := by
  obtain ⟨_,h⟩ := normalize f c
  obtain ⟨_,v⟩ := Relay.bodyAt h
  have clean := pruneClean (n := n) c
  obtain ⟨x,_,vs,head,r,s⟩ := Difference.extract v
  refine ⟨heights vs,?_⟩
  intro g p d
  rintro ⟨i,j⟩ he
  obtain ⟨hi,hj⟩ := p _ he
  cases r with
  | done => exact (Nat.not_lt_zero i hi).elim
  | take o t =>
    obtain ⟨_,op⟩ := Redirect.lookupArrow head rfl
    obtain ⟨_,dv⟩ := normalize d c
    obtain ⟨_,w⟩ := Tail.openAll op clean dv
    have ctx := List.forall_mem_cons.mpr ⟨(h.forget.closed clean).1,clean⟩
    have q := simultaneous (u := fun _ => first k) (.take o t) clean w
      (fun i h => by obtain ⟨_,a,b⟩ := s i h; exact ⟨_,a,_,ctx,b⟩)
    exact q i j hi hj ⟨_,_,l,.nil⟩ ⟨_,_,l,.nil⟩ ⟨_,_,.nil,.body (site he)⟩

end FrontierResearch.Pair
