import FrontierResearch.Conflict
namespace FrontierResearch.Check

def short (n : Nat) (ps : List Pattern) :=
  decide (ps.length ≤ blockLimit n) && ps.all fun p =>
    p.good && decide (0 < p.cost ∧ p.cost ≤ n ∧ p.height ≤ pathLimit n)

theorem shortIff : short n ps = true ↔ Fits n ps := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Pattern.good_iff,
    Fits,Pattern.small]

def letter (n : Nat) (c : Colour) := short n c.up && short n c.down

def fits (n : Nat) : Coloured → Bool
  | .var _ c => letter n c
  | .lam p c => letter n c && fits n p
  | .app p q c => letter n c && (fits n p && fits n q)

theorem fitsIff (n : Nat) (p : Coloured) : fits n p = true ↔ p.fits n := by
  induction p <;> simp_all [fits,letter,shortIff,Coloured.fits,Colour.fits]

def obstructionB (t : Term) (p : Coloured) :=
  letI := (outline t p).eqInner
  fails (outline t p).graph

theorem obstructionIff (t : Term) (p : Coloured) :
    obstructionB t p = true ↔ obstruction t p := by
  letI := (outline t p).eqInner
  exact failsIff _

/-- Check one supplied witness without enumerating the alphabet. -/
def verify (n : Nat) (t : Term) (p : Coloured) :=
  decide (p.erase = t) && fits n p && !obstructionB t p

theorem verifyIff (n : Nat) (t : Term) (p : Coloured) :
    verify n t p = true ↔ p ∈ paintings n t ∧ ¬ obstruction t p := by
  rw [← obstructionIff]
  simp [verify, fitsIff, inPaintings]

theorem verifySound (h : verify n t p = true) : Typable n t :=
  (structural _ _).mpr ⟨_,(verifyIff _ _ _).mp h⟩

/-- Complete decision by finite enumeration. Avoid the large alphabet
when the unmarked term passes. Prefer verify if given a candidate. -/
def decideOrder (n : Nat) (t : Term) :=
  verify n t (bare t) || (paintings n t).any (fun p => !obstructionB t p)

theorem decideOrderIff (n : Nat) (t : Term) : decideOrder n t = true ↔ Typable n t := by
  rw [decideOrder,Bool.or_eq_true,List.any_eq_true]
  constructor
  · rintro (h | ⟨p,m,h⟩)
    · exact verifySound h
    · exact (structural _ _).mpr ⟨_,m,fun f => by rw [(obstructionIff _ _).mpr f] at h; contradiction⟩
  · intro h
    obtain ⟨p,m,r⟩ := (structural _ _).mp h
    right
    refine ⟨_,m,?_⟩
    have ne := mt (obstructionIff _ _).mp r
    simp_all

end FrontierResearch.Check
