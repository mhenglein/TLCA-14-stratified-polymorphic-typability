import FrontierResearch.MonadicLimit

namespace FrontierResearch.Monadic
open Term Binding

abbrev Ink := Bool × Bool

def link : Ink → Neighbours Ink → Prop
  | z, .var _ (some w) => z.1 = true ∧ w.2 = true
  | _, _ => False

theorem linkQuery : Query (occurs link []) := .edge link

def ink (i j r : Nat) : Ink := (i == r,j == r)

/-- Use the same preorder as mark. The first point marks an occurrence.
The second point asks which lambda binds it. -/
def two (i j : Nat) : Nat → Term → Tree Ink
  | k, .var x => .var (ink i j k) x
  | k, .lam t => .lam (ink i j k) (two i j (k+1) t)
  | k, .app f x => .app (ink i j k) (two i j (k+1) f) (two i j (k+1+size f) x)

def edge (t : Term) (k : Nat) (stack : List Nat) (i j : Nat) :=
  occurs link (stack.map (ink i j)) (two i j k t)

def Pairs (t u : Term) := ∀ i j, edge t 1 [] i j ↔ edge u 1 [] i j

theorem atVar {stack : List Nat} (s : l < stack.length) :
    edge (.var l) k stack i j ↔ i = k ∧ j = stack[l] := by
  simp [edge,two,occurs,List.getElem?_eq_getElem s,link,ink]

theorem atLam : edge (.lam t) k stack i j ↔ edge t (k+1) (k :: stack) i j := by
  simp [edge,two,occurs,link]

theorem atApp : edge (.app f x) k stack i j ↔
    edge f (k+1) stack i j ∨ edge x (k+1+size f) stack i j := by
  simp [edge,two,occurs,link]

theorem interval {stack : List Nat} (s : Scoped stack.length t) (h : edge t k stack i j) :
    k ≤ i ∧ i < k + size t := by
  induction t generalizing k stack with
  | var =>
    have x := ((atVar s).mp h).1
    rw [size]
    omega
  | lam t ih =>
    have a := ih (stack := k :: stack) s (atLam.mp h)
    rw [size]
    omega
  | app f x l r =>
    rw [size]
    rcases atApp.mp h with a | b
    · have := l s.1 a; omega
    · have := r s.2 b; omega

theorem positions {xs : List Nat} (u : xs.Nodup) (a : i < xs.length) (b : j < xs.length)
    (e : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => cases a
  | cons x xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp u
    cases i <;> cases j
    · rfl
    · simp at e
      exact (no (e.symm ▸ List.getElem_mem _)).elim
    · simp at e
      exact (no (e ▸ List.getElem_mem _)).elim
    · exact congrArg Nat.succ (ih h _ _ e)

theorem sameSize (s : Silent.Shape t u) : size t = size u := by
  induction t generalizing u with
  | var => cases u <;> first | rfl | contradiction
  | lam t ih =>
    cases u <;> try contradiction
    rw [size,size,ih s]
  | app f t l r =>
    cases u <;> try contradiction
    rw [size,size,l s.1,r s.2]

/-- Equality of the tree shape and of one binary output reconstructs
the term. Ancestor positions form the environment for open subterms. -/
theorem rebuild {stack : List Nat} (sh : Silent.Shape t u)
    (c : Scoped stack.length t) (d : Scoped stack.length u)
    (uniq : stack.Nodup) (bound : ∀ x ∈ stack, x < k)
    (e : ∀ i j, edge t k stack i j ↔ edge u k stack i j) : t = u := by
  induction t generalizing k u stack with
  | var x =>
    cases u with
    | lam | app => contradiction
    | var y =>
      have a : x < stack.length := c
      have b : y < stack.length := d
      have q := (e k stack[x]).mp ((atVar a).mpr ⟨rfl,rfl⟩)
      exact congrArg Term.var (positions uniq a b ((atVar b).mp q).2)
  | lam t ih =>
    cases u with
    | var | app => contradiction
    | lam v =>
      apply congrArg Term.lam
      apply ih (stack := k :: stack) (k := k+1) sh c d
      · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl k (bound _ h),uniq⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · exact Nat.lt_succ_of_lt (bound x h)
      · exact fun i j => atLam.symm.trans ((e i j).trans atLam)
  | app f x l r =>
    cases u with
    | var | lam => contradiction
    | app g y =>
      have len := sameSize sh.1
      have a : f = g := by
        apply l (k := k+1) sh.1 c.1 d.1 uniq (fun z h => Nat.lt_succ_of_lt (bound z h))
        intro i j
        have q := e i j
        rw [atApp,atApp,← len] at q
        constructor
        · intro h
          exact (q.mp (.inl h)).resolve_right (fun z => by
            have := interval c.1 h; have := interval d.2 z; omega)
        · intro h
          exact (q.mpr (.inl h)).resolve_right (fun z => by
            have := interval d.1 h; have := interval c.2 z; omega)
      subst g
      apply congrArg (Term.app f)
      apply r (k := k+1+size f) sh.2 c.2 d.2 uniq
      · intro z h
        have := bound z h
        omega
      intro i j
      have q := e i j
      rw [atApp,atApp] at q
      constructor
      · intro h
        exact (q.mp (.inr h)).resolve_left (fun z => by
          have := interval c.2 h; have := interval d.1 z; omega)
      · intro h
        exact (q.mpr (.inr h)).resolve_left (fun z => by
          have := interval d.2 h; have := interval c.1 z; omega)

/-- This is an information statement only. -/
theorem twoPoints (n : Nat) : Determines Pairs n := by
  refine ⟨Typable n,fun _ _ => Iff.rfl,?_⟩
  intro t u ct cu h
  obtain ⟨_,m,b,q⟩ := h (.var 0)
  have e := rebuild (stack := []) (k := 1) (t := t) (u := u) (b m).1 ct cu
    (by simp) (by simp) (q m)
  rw [e]

theorem shadow :
    edge (.lam (.lam (.var 0))) 1 [] 3 2 ∧
    ¬ edge (.lam (.lam (.var 0))) 1 [] 3 1 ∧
    edge (.lam (.lam (.var 1))) 1 [] 3 1 := by
  simp [edge,two,occurs,ink,link]

end FrontierResearch.Monadic
