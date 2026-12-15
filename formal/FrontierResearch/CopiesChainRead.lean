import FrontierResearch.CopiesChain
import FrontierResearch.CopiesJump
import FrontierResearch.CopiesRead

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem dummyArity (r o : Nat) : arity (dummy r o) = r := by
  have a (j i : Nat) : arity (wrap j (.var i)) = j := by
    induction j <;> simp_all [wrap,arity]
  exact a _ _

/-- Read one successful list test. The predecessor is initially long.
Unless the current identity has a fixed jump, the next one stays long.
The number r of ignored arguments is independent of the test order k+1.
A jump also forces the two thresholds to agree. -/
theorem readChain (le : k ≤ r) {p : Nat → Ty} {cs : List (Fin m)}
    (slots : ∀ i : Fin m, ∃ q, Reduced (k+1) Δ ident (p i.val) q)
    (env : ∀ i : Fin m, Γ[i.val+d+1]? = some (p i.val))
    (c : Ready (k+1) Γ) (key : Γ[0]? = some v) (high : k+1 ≤ v.rightLen)
    (t : Present (k+1) Γ (chain r d cs)) :
    r = k ∧ ∃ i ∈ cs, Jump k (p i.val) := by
  induction cs generalizing d Γ v with
  | nil =>
    obtain ⟨_,_,t⟩ := t
    obtain ⟨l,_,alsoRight⟩ := readGate c (t.trim c.trim) t.forget
    have right := alsoRight (by omega)
    have := longVar l key high
    have := longDelay right key high
    omega
  | cons i cs ih =>
    obtain ⟨a,b,_,_,f,u⟩ := application t
    obtain ⟨g,_,alsoRight⟩ := readGate c (f.trim c.trim) f.forget
    have h := alsoRight (by omega)
    obtain ⟨_,op⟩ := Redirect.lookupArrow (again c (f.trim c.trim) g).choose_spec (env i)
    have ar := Tail.arityLE u
    rw [dummyArity] at ar
    obtain ⟨_,s⟩ := slots i
    rcases identityJump s op (Nat.le_trans le ar) with e | j
    · have w := c.cons (u.forget.closed c.clean) (u.trim c.trim)
      obtain ⟨_,z⟩ := Relay.bodyAt (again c (f.trim c.trim) h).choose_spec
      obtain ⟨⟨_,x⟩,y⟩ := SmallCalls.drop z w.clean
      have := longVar x.forget (i := 1) (by exact key) high
      have later : ∀ i : Fin m, (a::Γ)[i.val+(d+1)+1]? = some (p i.val) := by
        intro i
        rw [← Nat.add_assoc]
        exact env i
      obtain ⟨eq,j,hj,pj⟩ := ih (v := a) later w rfl (by omega) y
      exact ⟨eq,j,List.mem_cons_of_mem _ hj,pj⟩
    · have eq := (j op).1
      exact ⟨by omega,i,List.mem_cons_self,j⟩

theorem readGroup (le : k ≤ r) {p : Nat → Ty} {cs : List (Fin m)}
    (slots : ∀ i : Fin m, ∃ q, Reduced (k+1) Δ ident (p i.val) q)
    (env : ∀ i : Fin m, Γ[i.val]? = some (p i.val))
    (c : Ready (k+1) Γ) (t : Present (k+1) Γ (groupTest r cs)) :
    r = k ∧ ∃ i ∈ cs, Jump k (p i.val) := by
  obtain ⟨a,_,_,_,f,u⟩ := application t
  obtain ⟨_,w⟩ := Relay.bodyAt f
  have ar := Tail.arityLE u
  rw [dummyArity] at ar
  exact readChain (d := 0) le slots env (c.cons (u.forget.closed c.clean)
    (u.trim c.trim)) rfl (by omega) ⟨_,_,w⟩

theorem closeLength (g : Closes n Γ a b j) : b.rightLen = a.rightLen := by
  induction g with
  | nil => rfl
  | step _ _ _ ih => rw [rightLen,lenClose,ih]

theorem conflictFree (t : Present (k+1) Γ (conflictTest e))
    (l : Γ[e.1.val]? = some p) (r : Γ[e.2.val]? = some q)
    (a : Jump k p) (b : Jump k q) : False := by
  obtain ⟨x,_,_,_,f,u⟩ := application t
  have ⟨len,_⟩ := b (Redirect.lookupArrow f r).choose_spec
  obtain ⟨v,_,_,_,core,o,g,_⟩ := u.decompose
  cases core with
  | app s _ =>
    have high := (a (Redirect.lookupArrow s l).choose_spec).2
    have := Grow.fixed o high
    have := closeLength g
    omega

/-- At or below the intended order, any nonempty list of groups pins
the exact order. The extracted hit is still common to the whole row. -/
theorem readAt (le : k ≤ r) {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (h : Typable (k+1) (hitTerm r cs es)) :
    IndependentHit cs es ∧ (cs ≠ [] → r = k) := by
  obtain ⟨Γ,p,_,_,x,w⟩ := Overlap.unpack ((abstractBody (by omega)).mp h)
  have c : Ready (k+1) (Word.env m p Γ) := ⟨x.allClean,x.allTrim⟩
  have all : ∀ t ∈ requests r cs es, Present (k+1) (Word.env m p Γ) t :=
    fun _ ht => Overlap.seen (JointSupply.member ht) w
  rw [requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map] at all
  have group (s) (hs : s ∈ cs) := readGroup (p := p) (Δ := Γ) le
    (fun i => x.atSlot _ i.isLt) (fun i => Word.lookup i.isLt) c (all.1 s hs)
  refine ⟨⟨fun i => Jump k (p i.val),fun s hs => (group s hs).2,?_⟩,?_⟩
  · intro e he
    exact conflictFree (all.2 e he) (Word.lookup e.1.isLt) (Word.lookup e.2.isLt)
  · intro ne
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil cs ne
    exact (group s hs).1

theorem readHit {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (h : Typable (k+1) (hitTerm k cs es)) : IndependentHit cs es :=
  (readAt (Nat.le_refl _) h).1

end FrontierResearch.Copies
