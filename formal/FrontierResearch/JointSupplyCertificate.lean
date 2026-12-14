import FrontierResearch.JointSupplyDirect

namespace FrontierResearch.JointSupply.Certificate
open MixedLower MixedClose

/-- A finite assignment of heights and positions. The second component
of a mark is the arity minus one, as in the theorems. -/
structure Row where
  height : Nat
  marks : List (Nat × Nat)
  required : List Nat

def Row.series (a : Row) : Series :=
  ⟨a.height,fun d k => (d,k) ∈ a.marks,fun d => d ∈ a.required⟩

def good (n : Nat) (a : Row) : Bool :=
  decide (0 < a.height) && a.marks.all fun p =>
    decide (n ≤ p.2+1 ∧ p.1+(p.2+1) ≤ a.height) &&
    a.marks.all fun q => decide (p.1 = q.1 → p.1 ∈ a.required → p.2 = q.2)

theorem rowGood (h : good n a) : Good n a.series := by
  simp only [good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨fun d k p => (h.2 (d,k) p).1,
    fun d k j p q => (h.2 (d,k) p).2 (d,j) q rfl⟩,h.1⟩

def relates (n : Nat) (a : Row) (i : Nat) (b : Row) (j : Nat) : Bool :=
  decide (a.height - i = b.height - j) &&
    (a.marks.all fun p => decide (i ≤ p.1 →
      (j+(p.1-i),p.2) ∈ b.marks ∧ (p.1 ∈ a.required ↔ j+(p.1-i) ∈ b.required))) &&
    (b.marks.all fun p => decide (j ≤ p.1 → n ≤ (p.1-j)+1 → (i+(p.1-j),p.2) ∈ a.marks))

theorem relatesLink (h : relates n a i b j) :
    Link n (a.series.drop i) (b.series.drop j) := by
  simp only [relates,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_,?_⟩
  · intro d k p
    simpa only [Nat.add_sub_cancel_left,Row.series,Series.drop] using (h.1.2 (i+d,k) p (Nat.le_add_right ..)).1
  · intro d k z p
    have v := h.2 (j+d,k) p (Nat.le_add_right ..)
    simp only [Nat.add_sub_cancel_left] at v
    exact v z
  · intro d k p
    simpa only [Nat.add_sub_cancel_left,Row.series,Series.drop] using (h.1.2 (i+d,k) p (Nat.le_add_right ..)).2

def atRow (rows : List Row) (i : Nat) : Row := rows.getD i ⟨1,[],[]⟩
def table (rows : List Row) : Table := fun i => (atRow rows i).series

def agrees (n : Nat) (rows : List Row) (r : TailClose.Rule) : Bool :=
  let a := atRow rows r.low
  let b := atRow rows r.high
  match r.kind with
  | .plain => relates n a 0 b r.gap
  | .result => relates n b r.gap a 0
  | .input => b.marks.all fun p =>
      decide (p.1 = 0 → 0 ∈ b.required ∧ relates n a 0 b (p.2+1) = true)

theorem agreesRule (h : agrees n rows r) : Agree r n (table rows) := by
  unfold agrees at h
  unfold Agree
  cases y : r.kind with
  | plain =>
    simp only [y] at h ⊢
    have t := relatesLink h
    rw [Series.zero] at t
    exact t
  | result =>
    simp only [y] at h ⊢
    have t := relatesLink h
    rw [Series.zero] at t
    exact t
  | input =>
    simp only [y,List.all_eq_true,decide_eq_true_eq] at h ⊢
    intro k z
    obtain ⟨l,u⟩ := h (0,k) z rfl
    have t := relatesLink u
    rw [Series.zero] at t
    exact ⟨l,t⟩

def verify (x : MixedClose.Input) (rows : List Row) : Bool :=
  rows.all (good x.n) &&
    ((List.range x.m).all fun i => decide ((0,x.s i) ∈ (atRow rows i).marks)) &&
    x.rs.all (agrees x.n rows)

theorem verified (h : verify x rows) : Solution x (table rows) := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i => rowGood ?_,h.1.2,fun r z => agreesRule (h.2 r z)⟩
  rw [atRow,List.getD_eq_getElem?_getD]
  cases e : rows[i]? with
  | none => rfl
  | some a => exact h.1.1 _ (List.mem_of_getElem? e)

theorem answer {n m : Nat} {r : Nat → Nat} {ts : List Term} {es : List (Expr m)}
    (w : Compiled (n-2) m ts es) (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (original m r ts) = true ↔
      ∃ a, Solution (JointSupply.data n r es) a := by
  rw [agreement w pos l,← pass_iff (by omega) l,matching (by omega)]
  exact ⟨fun ⟨a,g,s,h⟩ => ⟨a,g,s,h⟩,fun ⟨a,h⟩ => ⟨a,h.good,h.slot,h.fits⟩⟩

end FrontierResearch.JointSupply.Certificate
