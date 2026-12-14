import FrontierResearch.JointSupplyBuild

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

def Seed (n : Nat) (r : Nat → Nat) (a : Fin m → Series) :=
  ∀ i, Valid n (a i) ∧ (a i).hit 0 (r i.val)

theorem Seed.present (h : Seed n r a) (i) : Present (a i) := ⟨_,_,(h i).2⟩

theorem seeds {r : Nat → Nat} (l : ∀ i, i < m → n ≤ r i+1)
    (x : Overlap.Inputs n m (fun i => first (r i)) Γ a) :
    Seed n r (fun i : Fin m => witness n (a i.val)) ∧
    Sources n (Word.env m a Γ) (names m) (fun i : Fin m => witness n (a i.val)) := by
  have h : Seed n r (fun i : Fin m => witness n (a i.val)) := by
    intro i
    obtain ⟨_,d⟩ := x.atSlot i.val i.isLt
    exact ⟨valid (d.trim x.trim),l _ i.isLt,TailDemand.clear (j := 0) d⟩
  exact ⟨h,fun i _ _ d => lookup x.allClean x.allTrim (Word.lookup i.isLt) (h.present i) d⟩

theorem assemble {a : Fin m → Series} (h : Seed (p+2) r a)
    (u : ∀ Γ, Clean (.scope 0) Γ → (∀ i : Fin m, Γ[i.val]? = some (model p (a i))) →
      ∃ z, Deriv (p+2) Γ t z) :
    Typable (p+2) (Overlap.block m (fun i => first (r i)) t) := by
  let A (i : Nat) := if l : i < m then model p (a ⟨i,l⟩) else bottom
  have f (i) (l : i < m) : Deriv (p+2) [] (first (r i)) (A i) := by
    simpa [A,l,model] using MixedBuild.supply (h ⟨i,l⟩).1 (h ⟨i,l⟩).2
  have cl i l := (f i l).closed (by simp [Clean])
  have c : Clean (.scope 0) (Word.env m A []) := by
    intro b hb
    simp [Word.env] at hb
    obtain ⟨i,l,rfl⟩ := hb
    exact cl i l
  have v : ∀ i : Fin m, (Word.env m A [])[i.val]? = some (model p (a i)) := by
    intro i
    rw [Word.lookup i.isLt]
    simp [A,i.isLt]
  obtain ⟨_,d⟩ := u _ c v
  exact ⟨[],_,by simp [Clean],Word.supply (Word.abstractAll cl d) f⟩

theorem possible_iff {ts : List (Expr m)} {r : Nat → Nat} (pos : 2 ≤ n)
    (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (program r ts) ↔ Possible n r ts := by
  constructor
  · intro d
    obtain ⟨Γ,a,_,_,x,w⟩ := Overlap.unpack (m := m) (u := fun i => first (r i))
      (b := .lam (collect (names m) ts)) d
    obtain ⟨h,y⟩ := seeds l x
    refine ⟨_,h,fun t e => ?_⟩
    obtain ⟨_,_,v⟩ := Overlap.seen (listed e (names m)) w
    exact ⟨_,extract h.present y x.allClean x.allTrim v⟩
  · obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
    rintro ⟨a,g,u⟩
    apply assemble (a := a) g
    intro Γ c v
    refine ⟨_,observer (by omega) c (fun t e => ?_)⟩
    obtain ⟨_,w⟩ := u t e
    exact ⟨_,realize (fun i => (g i).1) (Seed.present g) w c (fun i => .var (v i))⟩

end FrontierResearch.JointSupply
