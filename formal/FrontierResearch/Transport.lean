import FrontierResearch.Trees
import FrontierResearch.Replace

namespace FrontierResearch
namespace Term

def liftIndex (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Nat → Nat) : Term → Term
  | .var i => .var (ρ i)
  | .lam t => .lam (ren (liftIndex ρ) t)
  | .app s t => .app (ren ρ s) (ren ρ t)

abbrev shift := ren Nat.succ

theorem renBack (t : Term) {σ ρ : Nat → Nat} (inv : ∀ i, σ (ρ i) = i) : ren σ (ren ρ t) = t := by
  induction t generalizing σ ρ with
  | var i => simp [ren,inv]
  | app s t l r => simp [ren,l inv,r inv]
  | lam t p =>
    rw [ren,ren,p]
    intro i
    cases i <;> simp [liftIndex,inv]

/-- An ignored argument needs a fresh slot, even for open bodies. -/
abbrev discard (t : Term) : Term := .lam t.shift

end Term
open Ty

/-- At positive order the universal leaf can stand in for *any* free
assumption. Bound assumptions will be kept verbatim under renaming. -/
def Supplies (n : Nat) (σ : Nat → Ty) (Γ Δ : List Ty) (ρ : Nat → Nat) :=
  ∀ i a, Γ[i]? = some a →
    Δ[ρ i]? = some (a.sub σ) ∨ (1 ≤ n ∧ Δ[ρ i]? = some bottom)

theorem fromLeaf (d : Deriv n Γ t bottom) (le : 1 ≤ n) (c : Closed a) :
    Deriv n Γ t a :=
  .inst (b := .ref 0) d le (u := a) c

/-- The atom substitution in the induction lets us choose the name at
a generalization afresh, even when Δ contains additional free atoms. -/
theorem Deriv.transfer (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ)
    (s : Proper n σ) (f : Supplies n σ Γ Δ ρ) :
    Deriv n Δ (t.ren ρ) (a.sub σ) := by
  induction d generalizing Δ ρ σ with
  | @var Γ i a e =>
    rcases f i a e with q | ⟨le,q⟩
    · exact .var q
    · exact fromLeaf (.var q) le (subScope (c _ (List.mem_of_getElem? e)) s)
  | @lam a Γ t b ca _ h =>
    refine .lam (subScope ca s) (h (by simp [Clean,ca]; exact c) s ?_)
    intro i w e
    cases i with
    | zero =>
      obtain rfl : a = w := Option.some.inj e
      exact .inl rfl
    | succ i => exact f i w e
  | app _ _ l r => exact .app (l c s f) (r c s f)
  | @gen x Γ t a hx _ h =>
    obtain ⟨y,v⟩ := pickFresh (a.sub σ :: Δ)
    have fresh := v _ List.mem_cons_self
    rw [sub,← subGen (x := x) (i := 0) fresh]
    refine .gen (fun b e => v _ (List.mem_cons_of_mem _ e))
      (h c (s.put (x := x) (u := .atom y) True.intro True.intro) ?_)
    intro i w e
    rw [freshPut (hx w (List.mem_of_getElem? e))]
    exact f i w e
  | inst _ k cl h =>
    rw [subOpen _ s]
    exact .inst (h c s f) (by rw [subLevel _ s]; exact k) (subScope cl s)

theorem Deriv.move (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ)
    (f : ∀ i w, Γ[i]? = some w →
      Δ[ρ i]? = some w ∨ (1 ≤ n ∧ Δ[ρ i]? = some bottom)) :
    Deriv n Δ (t.ren ρ) a := by
  have h : Supplies n atom Γ Δ ρ := by
    intro i w e
    rw [subId]
    exact f i w e
  simpa only [subId] using d.transfer c properAtom h

def leavesEnv (k : Nat) := List.replicate k bottom

theorem leavesClean (k : Nat) : Clean (.scope 0) (leavesEnv k) := by
  intro a h
  obtain rfl : a = bottom := (List.mem_replicate.mp h).2
  exact Nat.zero_lt_one

theorem Term.renId (t : Term) : t.ren id = t := by
  have e : liftIndex id = id := by funext i; cases i <;> rfl
  induction t <;> simp_all [ren]

theorem Deriv.free (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ)
    (pos : 1 ≤ n) (le : Γ.length ≤ k) : Deriv n (leavesEnv k) t a := by
  have h : Deriv n (leavesEnv k) (t.ren id) a := by
    apply d.move c
    intro i w e
    have lt : i < k := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp e).choose le
    exact .inr ⟨pos,by simp [leavesEnv,lt]⟩
  rwa [Term.renId] at h

theorem freeAssumptions (pos : 1 ≤ n) :
    Typable n t ↔ ∃ k a, Deriv n (leavesEnv k) t a := by
  constructor
  · rintro ⟨Γ,a,c,d⟩
    exact ⟨Γ.length,a,d.free c pos (Nat.le_refl _)⟩
  · rintro ⟨k,a,d⟩
    exact ⟨_,a,leavesClean k,d⟩

theorem Typable.argument (h : Typable n (.app t u)) : Typable n u := by
  obtain ⟨Γ,a,c,d⟩ := h
  obtain ⟨_,_,_,q⟩ := appParts d
  exact ⟨_,_,c,q⟩

theorem Typable.function (h : Typable n (.app t u)) : Typable n t := by
  obtain ⟨Γ,a,c,d⟩ := h
  obtain ⟨_,_,q,_⟩ := appParts d
  exact ⟨_,_,c,q⟩

theorem Typable.body (h : Typable n (.lam t)) : Typable n t := by
  obtain ⟨Γ,a,c,d⟩ := h
  generalize eq : Term.lam t = s at d
  induction d with
  | var | app => cases eq
  | lam cl b =>
    cases eq
    exact ⟨_,_,by simp [Clean,cl]; exact c,b⟩
  | gen _ _ h | inst _ _ _ h => exact h c eq

theorem discardBody (pos : 1 ≤ n) (h : Typable n t.discard) : Typable n t := by
  obtain ⟨Γ,a,c,d⟩ := h.body
  have q : Deriv n (leavesEnv (Γ.length+1)) ((t.ren Nat.succ).ren Nat.pred) a := by
    apply d.move c
    intro i w e
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    exact .inr ⟨pos, by simp [leavesEnv,show i - 1 < Γ.length+1 by omega]⟩
  rw [Term.renBack t (fun _ => rfl)] at q
  exact ⟨_,_,leavesClean _,q⟩

end FrontierResearch
