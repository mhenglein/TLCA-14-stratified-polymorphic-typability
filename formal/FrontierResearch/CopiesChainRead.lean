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
Unless the current identity has a fixed jump, the next one stays long. -/
theorem readChain {p : Nat → Ty} {cs : List (Fin m)}
    (slots : ∀ i : Fin m, ∃ q, Reduced (k+1) Δ ident (p i.val) q)
    (env : ∀ i : Fin m, Γ[i.val+d+1]? = some (p i.val))
    (c : Ready (k+1) Γ) (key : Γ[0]? = some v) (high : k+1 ≤ v.rightLen)
    (t : Present (k+1) Γ (chain k d cs)) :
    ∃ i ∈ cs, Jump k (p i.val) := by
  induction cs generalizing d Γ v with
  | nil =>
    obtain ⟨_,_,t⟩ := t
    obtain ⟨l,r⟩ := common c t
    have := longVar l key high
    have := longDelay r key high
    omega
  | cons i cs ih =>
    obtain ⟨a,b,_,_,f,u⟩ := application t
    obtain ⟨g,h⟩ := common c f
    obtain ⟨_,op⟩ := Redirect.lookupArrow (again c (f.trim c.trim) g).choose_spec (env i)
    have ar := Tail.arityLE u
    rw [dummyArity] at ar
    obtain ⟨_,s⟩ := slots i
    rcases identityJump s op ar with e | j
    · have w := c.cons (u.forget.closed c.clean) (u.trim c.trim)
      obtain ⟨_,z⟩ := Relay.bodyAt (again c (f.trim c.trim) h).choose_spec
      obtain ⟨⟨_,x⟩,y⟩ := SmallCalls.drop z w.clean
      have := longVar x.forget (i := 1) (by exact key) high
      have later : ∀ i : Fin m, (a::Γ)[i.val+(d+1)+1]? = some (p i.val) := by
        intro i
        rw [← Nat.add_assoc]
        exact env i
      obtain ⟨j,hj,pj⟩ := ih (v := a) later w rfl (by omega) y
      exact ⟨j,List.mem_cons_of_mem _ hj,pj⟩
    · exact ⟨i,List.mem_cons_self,j⟩

theorem readGroup {p : Nat → Ty} {cs : List (Fin m)}
    (slots : ∀ i : Fin m, ∃ q, Reduced (k+1) Δ ident (p i.val) q)
    (env : ∀ i : Fin m, Γ[i.val]? = some (p i.val))
    (c : Ready (k+1) Γ) (t : Present (k+1) Γ (groupTest k cs)) :
    ∃ i ∈ cs, Jump k (p i.val) := by
  obtain ⟨a,_,_,_,f,u⟩ := application t
  obtain ⟨_,w⟩ := Relay.bodyAt f
  have ar := Tail.arityLE u
  rw [dummyArity] at ar
  exact readChain (d := 0) slots env (c.cons (u.forget.closed c.clean)
    (u.trim c.trim)) rfl ar ⟨_,_,w⟩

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

theorem readHit {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (h : Typable (k+1) (hitTerm k cs es)) : IndependentHit cs es := by
  obtain ⟨Γ,p,_,_,x,w⟩ := Overlap.unpack ((abstractBody (by omega)).mp h)
  have c : Ready (k+1) (Word.env m p Γ) := ⟨x.allClean,x.allTrim⟩
  have all : ∀ t ∈ requests k cs es, Present (k+1) (Word.env m p Γ) t :=
    fun _ ht => Overlap.seen (JointSupply.member ht) w
  rw [requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map] at all
  refine ⟨fun i => Jump k (p i.val),?_,?_⟩
  · intro s hs
    exact readGroup (p := p) (Δ := Γ) (fun i => x.atSlot _ i.isLt)
      (fun i => Word.lookup i.isLt) c (all.1 s hs)
  · intro e he
    exact conflictFree (all.2 e he) (Word.lookup e.1.isLt) (Word.lookup e.2.isLt)

end FrontierResearch.Copies
