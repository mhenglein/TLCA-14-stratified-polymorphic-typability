import FrontierResearch.SpanBuild

namespace FrontierResearch.Span
open Term Ty Word

/-- A fresh final parameter receives the trees in reverse list order. -/
def collect : List (Tree m) → Term
  | [] => .var 0
  | t :: ts => .app (collect ts) (t.term 1)

def program (k : Nat) (ts : List (Tree m)) : Term := block m k (.lam (collect ts))

def Pass (k : Nat) (ts : List (Tree m)) : Prop :=
  ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ ∀ t ∈ ts, t.Fits k h

def Ready (k : Nat) (ts : List (Tree m)) : Prop :=
  ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ ∀ t ∈ ts, t.Enough k h

theorem site {t : Tree m} {ts : List (Tree m)} (p : t ∈ ts) : Site (m := m) t 1 (collect ts) := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rcases List.mem_cons.mp p with rfl | e
    · exact .arg (.here rfl)
    · exact .fn (ih e)

theorem lower (le : n ≤ k+1) (ok : Typable n (program k ts)) : Pass k ts := by
  obtain ⟨h,p,q⟩ := required le ok
  exact ⟨h,p,fun t e => q .nil (.under (site e))⟩

theorem atObserver (pos : 1 ≤ n) (c : Clean (.scope 0) Γ)
    (z : Γ[0]? = some bottom) (p : ∀ t ∈ ts, ∃ b, Deriv n Γ (Tree.term 1 t) b) :
    Deriv n Γ (collect ts) bottom := by
  induction ts with
  | nil => exact .var z
  | cons t ts ih =>
    obtain ⟨_,q⟩ := p t List.mem_cons_self
    have d := ih fun a e => p a (List.mem_cons_of_mem _ e)
    exact .app (fromLeaf d pos ⟨q.closed c,Nat.zero_lt_one⟩) q

/-- The hypothesis concerns just the trees. The common row types
the whole program, including all applications to the projections. -/
theorem assemble {ts : List (Tree m)} {a : Fin m → Ty} (pos : 1 ≤ n)
    (p : ∀ i, Deriv n [] (first k) (a i))
    (read : ∀ Γ, Clean (.scope 0) Γ → (∀ i, Γ[i.val+1]? = some (a i)) →
      ∀ t ∈ ts, ∃ b, Deriv n Γ (Tree.term 1 t) b) :
    Typable n (program k ts) := by
  let v (i : Nat) := if h : i < m then a ⟨i,h⟩ else bottom
  have supplied (i) (e : i < m) : Deriv n [] (first k) (v i) := by
    simpa [v,e] using p ⟨i,e⟩
  have cl i l := (supplied i l).closed (by simp [Clean])
  have c : Clean (.scope 0) (bottom :: env m v []) := by
    intro b hb
    simp [env] at hb
    rcases hb with rfl | ⟨i,l,rfl⟩
    · exact Nat.zero_lt_one
    · exact cl i l
  have slots (i : Fin m) : (bottom :: env m v [])[i.val+1]? = some (a i) := by
    change (env m v [])[i.val]? = _
    rw [Word.lookup i.isLt]
    simp [v]
  have body := atObserver pos c rfl (read _ c slots)
  have obs : Deriv n (env m v []) (.lam (collect ts)) (.arr bottom bottom) :=
    .lam Nat.zero_lt_one body
  exact ⟨[],_,by simp [Clean],Word.supply (abstractAll cl obs) supplied⟩

theorem upper (pos : 2 ≤ n) (ok : k+2 ≤ n ∨ Ready k ts) :
    Typable n (program k ts) := by
  rcases ok with hi | ⟨h,p,q⟩
  · apply assemble (a := fun _ => selector k) (by omega) (fun _ => projectionType k n)
    exact fun _ c v t _ => ⟨_,t.flexible hi c v⟩
  · apply assemble (a := fun i => line k h (h i)) (by omega) (fun i => supply n k h i (p i))
    exact fun _ c v t e => ⟨_,Tree.build pos (q t e) c v⟩

end FrontierResearch.Span
