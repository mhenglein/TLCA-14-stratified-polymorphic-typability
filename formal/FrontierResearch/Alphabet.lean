import FrontierResearch.Walks

namespace FrontierResearch

/-- Finite products, with an arbitrary procedure for combining the choices. -/
def cross (l : List A) (r : List B) (f : A → B → C) :=
  l.flatMap fun a => r.map (f a)

theorem inCross {l : List A} {r : List B} {f : A → B → C} :
    c ∈ cross l r f ↔ ∃ a ∈ l, ∃ b ∈ r, f a b = c := by simp [cross]

def shortLists (L : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => [] :: cross L (shortLists L k) List.cons

theorem inShort {l : List A} :
    l ∈ shortLists L k ↔ l.length ≤ k ∧ ∀ a ∈ l, a ∈ L := by
  induction k generalizing l with
  | zero => cases l <;> simp [shortLists]
  | succ k i =>
    cases l with
    | nil => simp [shortLists]
    | cons a l =>
      simp only [shortLists,List.mem_cons,inCross,List.cons.injEq]
      simp [i]
      <;> grind

namespace Pattern

def shapes : Nat → List Pattern
  | 0 => [.blank,.pin]
  | k+1 => [.blank,.pin] ++ (shapes k).map unary ++ cross (shapes k) (shapes k) branch

theorem inShapes {p : Pattern} : p ∈ shapes k ↔ p.height ≤ k := by
  induction k generalizing p with
  | zero => cases p <;> simp [shapes,height]
  | succ k i => cases p <;> simp [shapes,height,inCross,i] <;> omega

def good : Pattern → Bool
  | .blank | .pin => true
  | .branch l r => l.good && r.good && decide (max l.cost r.cost ≠ 0)
  | .unary p => p.good && decide (p.cost ≠ 0)

theorem good_iff (p : Pattern) : p.good = true ↔ p.valid := by
  induction p <;> simp_all [good,valid,and_assoc] <;> grind

def choices (n : Nat) :=
  (shapes (pathLimit n)).filter fun p => p.good && decide (0 < p.cost ∧ p.cost ≤ n)

theorem inChoices : p ∈ choices n ↔ small n p := by
  simp only [choices,List.mem_filter,inShapes,Bool.and_eq_true,good_iff,decide_eq_true_eq,small]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩, fun h => ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩⟩

end Pattern

/-- This list depends on n alone. Its size is intentionally a coarse bound. -/
def alphabet (n : Nat) : List Colour :=
  let L := shortLists (Pattern.choices n) (blockLimit n)
  cross L L Colour.mk

theorem inAlphabet {c : Colour} : c ∈ alphabet n ↔ c.fits n := by
  cases c
  simp [alphabet,inCross,inShort,Pattern.inChoices,Colour.fits,Fits]

def paintings (n : Nat) : Term → List Coloured
  | .var i => (alphabet n).map (.var i)
  | .lam t => cross (paintings n t) (alphabet n) Coloured.lam
  | .app l r => (paintings n l).flatMap fun p =>
      cross (paintings n r) (alphabet n) (Coloured.app p)

theorem inPaintings {p : Coloured} :
    p ∈ paintings n t ↔ p.erase = t ∧ p.fits n := by
  induction t generalizing p with
  | var i =>
    cases p <;> simp [paintings,inAlphabet,Coloured.erase,Coloured.fits,eq_comm] <;> grind
  | lam t i =>
    cases p <;> simp [paintings,inCross,inAlphabet,i,Coloured.erase,Coloured.fits]
    <;> grind
  | app l r i j =>
    cases p <;> simp [paintings,inCross,inAlphabet,i,j,Coloured.erase,Coloured.fits]
    <;> grind

/-- A finite disjunction. Neither the alphabet nor the test takes a type
witness, an auxiliary graph, a bound on types, or a derivation as input. -/
theorem finiteWalks (n : Nat) (t : Term) :
    Typable n t ↔ ∃ p ∈ paintings n t, clear (outline t p).graph := by
  simp only [noForbiddenWalks,inPaintings,and_assoc]

theorem excluded (n : Nat) (t : Term) :
    ¬ Typable n t ↔ ∀ p ∈ paintings n t,
      let G := (outline t p).graph
      Bad (G.map (Fact.rename (fuse G))) := by
  classical
  simp [finiteWalks,clear]

def bare : Term → Coloured
  | .var i => .var i ⟨[],[]⟩
  | .lam t => .lam (bare t) ⟨[],[]⟩
  | .app l r => .app (bare l) (bare r) ⟨[],[]⟩

end FrontierResearch
