import FrontierResearch.DifferenceObserve

namespace FrontierResearch.Difference
open Term Ty Uniform Descent Word Switch Hide

abbrev Graph := List (Nat × Nat)
def Fits (m : Nat) (g : Graph) := ∀ e ∈ g, e.1 < m ∧ e.2 < m

/-- Each edge contributes a single application to a fresh observer.
Vertex zero denotes the last of the m parameters before the observer. -/
def emit : Graph → Term
  | [] => .var 0
  | (i,j) :: es => .app (emit es) (.app (.var (i+1)) (.var (j+1)))

def table (m : Nat) (g : Graph) := wrap m (.lam (emit g))
def program (m k : Nat) (g : Graph) := give m (table m g) (fun _ => first k)
def Balanced (g : Graph) := ∃ h : Nat → Nat, ∀ e ∈ g, h e.1 = h e.2 + 1

theorem site (e : (i,j) ∈ g) : Edge (i+1) (j+1) (emit g) := by
  induction g with
  | nil => contradiction
  | cons a g ih =>
    rcases List.mem_cons.mp e with h | k
    · subst a; exact .arg .here
    · exact .fn (ih k)

theorem required (p : Fits m g) (l : n ≤ k+1) (d : Typable n (program m k g)) :
    Balanced g := by
  obtain ⟨h,s⟩ := observed (m := m) (t := .lam (emit g))
    (u := fun _ => first k) .nil .here d
  refine ⟨h,?_⟩
  rintro ⟨i,j⟩ e
  exact s i j (p _ e).1 (p _ e).2 ⟨_,_,l,.nil⟩ ⟨_,_,l,.nil⟩ ⟨_,_,.nil,.body (site e)⟩

/-- Successive monomorphic uses of the first input with fresh ignored
parameters. The zero height still denotes a whole projection. -/
def layer (k : Nat) (a : Ty) := Ty.arr a (waitFor k a)
def stack (k : Nat) : Nat → Ty
  | 0 => layer k bottom
  | j+1 => layer k (stack k j)

theorem stackAt (n k j : Nat) : Deriv n [] (first k) (stack k j) := by
  induction j with
  | zero => exact monoFirst _ (by simp [Clean]) Nat.zero_lt_one
  | succ j ih => exact monoFirst _ (by simp [Clean]) (ih.closed (by simp [Clean]))

/-- Positions can be typed uniformly before the list of calls is built. -/
def Accepts (n : Nat) (a : Nat → Ty) (e : Nat × Nat) :=
  ∀ {Γ : List Ty}, Γ[e.1+1]? = some (a e.1) → Γ[e.2+1]? = some (a e.2) →
    ∃ b, Deriv n Γ (.app (.var (e.1+1)) (.var (e.2+1))) b

theorem assign (k : Nat) (n : Nat) (g : Graph)
    (ok : k+2 ≤ n ∨ Balanced g) :
    ∃ a : Nat → Ty, (∀ i, Deriv n [] (first k) (a i)) ∧ ∀ e ∈ g, Accepts n a e := by
  rcases ok with hi | ⟨h,z⟩
  · refine ⟨fun _ => selector k,fun _ => projectionType k n,?_⟩
    intro e _ Γ i j
    exact ⟨_,.app (startCall (.var i) hi (selectorClosed k)) (.var j)⟩
  · refine ⟨fun i => stack k (h i),fun i => stackAt n k _,?_⟩
    intro e he Γ i j
    simp only [z _ he] at i
    exact ⟨_,.app (.var i) (.var j)⟩

theorem emitAt (pos : 1 ≤ n) (p : Fits m g) (c : Clean (.scope 0) (bottom :: env m a []))
    (ok : ∀ e ∈ g, Accepts n a e) :
    Deriv n (bottom :: env m a []) (emit g) bottom := by
  induction g with
  | nil => exact .var rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := p e List.mem_cons_self
    obtain ⟨b,v⟩ := ok e List.mem_cons_self (Γ := bottom :: env m a [])
      (Word.lookup i) (Word.lookup j)
    have h := ih (fun q h => p q (List.mem_cons_of_mem _ h))
      (fun q h => ok q (List.mem_cons_of_mem _ h))
    rcases e with ⟨_,_⟩
    exact .app (fromLeaf h pos (a := .arr b bottom) ⟨v.closed c,Nat.zero_lt_one⟩) v

theorem tableAt (pos : 1 ≤ n) (p : Fits m g) (ca : ∀ i, Closed (a i))
    (ok : ∀ e ∈ g, Accepts n a e) :
    Deriv n [] (table m g) (arrow m a (.arr bottom bottom)) := by
  have c : Clean (.scope 0) (bottom :: env m a []) := by
    intro b hb
    simp [env] at hb
    rcases hb with rfl | ⟨i,_,rfl⟩
    · exact Nat.zero_lt_one
    · exact ca i
  exact abstractAll (fun i _ => ca i) (.lam Nat.zero_lt_one (emitAt pos p c ok))

theorem exact (pos : 1 ≤ n) (p : Fits m g) :
    Typable n (program m k g) ↔ k+2 ≤ n ∨ Balanced g := by
  constructor
  · intro d
    by_cases l : k+2 ≤ n
    · exact .inl l
    exact .inr (required p (by omega) d)
  · intro ok
    obtain ⟨a,d,e⟩ := assign k n g ok
    have f := tableAt pos p (fun i => (d i).closed (by simp [Clean])) e
    exact ⟨[],_,by simp [Clean],supply f (fun i _ => d i)⟩

end FrontierResearch.Difference
