import FrontierResearch.BindingTest

namespace FrontierResearch.Binding
open Term Silent

/-- One query to an address of the original input. Even a lambda query
returns the entire list of paths to its uses. -/
inductive Reply where
  | missing
  | index (i : Nat)
  | binder (paths : List (List Side))
  | application

def probe (t : Term) (p : List Side) : Reply :=
  match At t p with
  | none => .missing
  | some (.var i) => .index i
  | some (.lam b) => .binder (Uses 0 b)
  | some (.app _ _) => .application

def size : Term → Nat
  | .var _ => 1
  | .lam t => size t + 1
  | .app a b => size a + size b + 1

/-- A chain of r independent copies. All terms inserted here are closed. -/
def copies (x : Term) : Nat → Term
  | 0 => ident
  | r+1 => .app (.lam x) (copies x r)

/-- Replace just copy i. -/
def changeOne (x y : Term) : Nat → Nat → Term
  | 0, _ => ident
  | r+1, 0 => .app (.lam y) (copies x r)
  | r+1, i+1 => .app (.lam x) (changeOne x y r i)

/-- A query inside a copy can read at most this copy. -/
def block : List Side → Nat
  | .arg :: p => block p + 1
  | _ => 0

theorem cost (x : Term) (r : Nat) : size (copies x r) = 2 + r * (size x + 2) := by
  induction r with
  | zero => simp [copies,size,ident]
  | succ r ih => rw [copies,size,size,ih,Nat.succ_mul]; omega

theorem untouched (x y : Term) (i r : Nat) (p : List Side) (h : block p ≠ i) :
    probe (changeOne x y r i) p = probe (copies x r) p := by
  induction r generalizing p i with
  | zero => rfl
  | succ r ih =>
    cases p with
    | nil => cases i <;> rfl
    | cons s p =>
      cases s with
      | body => cases i <;> rfl
      | fn =>
        cases i with
        | zero => exact (h rfl).elim
        | succ => rfl
      | arg =>
        cases i with
        | zero => rfl
        | succ i => exact ih i p (fun e => h (congrArg Nat.succ e))

theorem conjunction (pos : 1 ≤ n) (cx : Scoped 0 x) :
    Typable n (.app (.lam x) z) ↔ Typable n x ∧ Typable n z := by
  have e := erasing (t := x) (u := z) pos
  unfold Term.discard shift at e
  rwa [cx.keepRen (by simp)] at e

theorem copiesOk (pos : 1 ≤ n) (cx : Scoped 0 x) (ok : Typable n x) (r : Nat) :
    Scoped 0 (copies x r) ∧ Typable n (copies x r) := by
  induction r with
  | zero =>
    exact ⟨Nat.zero_lt_one,[],_,by simp [Clean],
      .lam (a := .atom 0) True.intro (.var rfl)⟩
  | succ r ih =>
    have c := cx.ren (ρ := id) (k := 1) (by simp)
    rw [renId] at c
    exact ⟨⟨c,ih.1⟩,(conjunction pos cx).mpr ⟨ok,ih.2⟩⟩

theorem oneFailure (pos : 1 ≤ n) (cx : Scoped 0 x) (cy : Scoped 0 y)
    (ok : Typable n x) (no : ¬ Typable n y) (z : Protected R y x) (lt : i < r) :
    Scoped 0 (changeOne x y r i) ∧ ¬ Typable n (changeOne x y r i) ∧
    Protected R (changeOne x y r i) (copies x r) := by
  have one : ∀ {t : Term}, Scoped 0 t → Scoped 1 t := by
    intro t c
    have d := c.ren (ρ := id) (k := 1) (by simp)
    rwa [renId] at d
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero =>
      obtain ⟨J,h,p,q⟩ := z
      exact ⟨⟨one cy,(copiesOk pos cx ok r).1⟩,fun d => no ((conjunction pos cy).mp d).1,
        J,.app (.lam h) (Surround.refl _),p,q⟩
    | succ i =>
      obtain ⟨c,b,J,h,p,q⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨⟨one cx,c⟩,fun d => b ((conjunction pos cx).mp d).2,
        J,.app (Surround.refl _) h,p,q⟩

theorem missed (ps : List (List Side)) (few : ps.length < r) :
    ∃ i, i < r ∧ ∀ p ∈ ps, block p ≠ i := by
  apply Classical.byContradiction
  intro h
  have sub : List.range r ⊆ ps.map block := by
    intro i m
    apply Classical.byContradiction
    intro w
    exact h ⟨i,List.mem_range.mp m,fun p e b => w (List.mem_map.mpr ⟨p,e,b⟩)⟩
  have := List.nodup_range.length_le_of_subset sub
  simp at this
  omega

/-- Even a certificate chosen after seeing the input must inspect r
sites on this positive instance. No limit on contextual tests. -/
theorem linear (pos : 1 ≤ n) (c : Compatible R)
    (cx : Scoped 0 x) (cy : Scoped 0 y) (ok : Typable n x) (no : ¬ Typable n y)
    (z : Protected R y x) (r : Nat) :
    ∃ a, Scoped 0 a ∧ Typable n a ∧ size a = 2 + r * (size x + 2) ∧
      ∀ ps : List (List Side), ps.length < r →
        ∃ b, Scoped 0 b ∧ ¬ Typable n b ∧ Tests R b a ∧
          ∀ p ∈ ps, probe b p = probe a p := by
  obtain ⟨s,v⟩ := copiesOk pos cx ok r
  refine ⟨_,s,v,cost x r,?_⟩
  intro ps few
  obtain ⟨i,lt,miss⟩ := missed ps few
  obtain ⟨cb,nb,t⟩ := oneFailure pos cx cy ok no z lt
  exact ⟨_,cb,nb,t.tests c,fun p e => untouched x y i r p (miss p e)⟩

end FrontierResearch.Binding
