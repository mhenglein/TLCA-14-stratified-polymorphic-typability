import FrontierResearch.JointSupplyTrial

namespace FrontierResearch.JointSupply
open Term Ty Shell

theorem collectAll {ts : List Term} (pos : 1 ≤ n) (c : Clean (.scope 0) Γ)
    (h : ∀ t ∈ ts, ∃ b, Deriv n Γ t b) :
    Deriv n Γ (.lam (ts.foldr (fun t f => .app f t.shift) (.var 0))) (.arr bottom bottom) := by
  have cl : Closed bottom := Nat.zero_lt_one
  apply Deriv.lam cl
  induction ts with
  | nil => exact .var rfl
  | cons t ts ih =>
    obtain ⟨⟨_,d⟩,w⟩ := List.forall_mem_cons.mp h
    exact .app (fromLeaf (ih w) pos ⟨d.closed c,cl⟩) (d.shift c)

theorem listOf {r : Nat → Nat} {a : Nat → Ty}
    (pos : 1 ≤ n) (g : ∀ i, i < m → Deriv n [] (first (r i)) (a i))
    (h : ∀ Γ, Clean (.scope 0) Γ → (∀ i, i < m → Γ[i]? = some (a i)) →
      ∀ t ∈ ts, ∃ b, Deriv n Γ t b) :
    Typable n (original m r ts) := by
  have cl i l := (g i l).closed (by simp [Clean])
  have c : Clean (.scope 0) (Word.env m a []) := by
    intro b hb
    simp [Word.env] at hb
    obtain ⟨i,l,rfl⟩ := hb
    exact cl i l
  have d := collectAll pos c (h _ c (fun _ l => Word.lookup l))
  exact ⟨[],_,by simp [Clean],Word.supply (Word.abstractAll cl d) g⟩

theorem arrowsLast (j) (y b : Ty) :
    arrows y (j+1) b = arrows y j (.arr y b) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Ty.arr y) ih

theorem typeMany (j) (x : Γ[0]? = some (arrows y j b)) (u : Γ[3]? = some y) :
    Deriv n Γ (many j) b := by
  induction j generalizing b with
  | zero => exact .var x
  | succ j ih =>
    rw [arrowsLast] at x
    exact .app (ih x) (.var u)

theorem fnMany (j) (c : Closed (arrows y j b)) (u : Γ[2]? = some y) :
    Deriv n Γ (.lam (many j)) (.arr (arrows y j b) b) :=
  .lam c (typeMany _ rfl u)

theorem holdName (i d) (c : Clean (.scope 0) Γ) (x : Γ[i]? = some a) (cy : Closed y) :
    Deriv n Γ (delay i d) (arrows y d a) := by
  rw [heldName]
  exact typeHold _ (.var x) c cy

theorem typeTrial (j d : Nat) (e : arrows y d a = arrows y j b)
    (c : Clean (.scope 0) Γ) (x : Γ[0]? = some a) (z : Γ[1]? = some a)
    (u : Γ[2]? = some y) : Deriv n Γ (trial j d d) b := by
  have cy := c _ (List.mem_of_getElem? u)
  have ca := (holdName (n := n) _ d c x cy).closed c
  rw [e] at ca
  have f := fnMany (n := n) j ca u
  have fc := f.closed c
  have c' : Clean (.scope 0) (_ :: Γ) := List.forall_mem_cons.mpr ⟨fc,c⟩
  have cb := fc.2
  have c'' : Clean (.scope 0) (b :: _ :: Γ) := List.forall_mem_cons.mpr ⟨cb,c'⟩
  have dx := holdName (n := n) 1 d c' x cy
  have dz := holdName (n := n) 3 d c'' z cy
  rw [e] at dx dz
  exact .app (.lam fc (.app (.lam cb (.app (.var rfl) dz)) (.app (.var rfl) dx))) f

def three (x z y : Ty) : Nat → Ty
  | 0 => x
  | 1 => z
  | _ => y

def proj (k : Nat) (y : Ty) : Ty := .arr y (waitFor k y)

def exampleTypes (r : Nat → Nat) : Nat → Ty :=
  let y := selector (r 2)
  three (proj (r 0) y) (proj (r 1) y) y

theorem exampleSeeds (r : Nat → Nat) (i : Nat) (l : i < 3) :
    Deriv n [] (first (r i)) (exampleTypes r i) := by
  match i with
  | 0 | 1 => exact Switch.monoFirst _ (by simp [Clean]) (selectorClosed (r 2))
  | 2 => exact projectionType _ _
  | i+3 => omega

end FrontierResearch.JointSupply
