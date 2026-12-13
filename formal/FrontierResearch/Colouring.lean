import FrontierResearch.Assemble
namespace FrontierResearch
open Ty Layout Coloured

theorem colourTree (p : Reduced n Γ t b q) (h : Clean (.scope 0) Γ) (m : TrimEnv n Γ)
    (r : Palette z σ) :
    ∃ P : Coloured, P.erase = t ∧ P.fits n ∧
      ∀ {X : Type} (f : X → Ty) (E : List X) (y : X),
        E.map f = Γ.map (sub σ) → f y = b.sub σ → (P.draw z E y).Real f := by
  induction t generalizing Γ q b z σ with
  | var i =>
    obtain ⟨a,c,τ,l,ok,_,env,w⟩ := chooseColour p h m r
    cases l with
    | var lookup =>
      refine ⟨.var i c,rfl,ok,?_⟩
      intro X f E y e j
      have g : (E.map f)[i]? = some (a.sub τ) := by rw [e,← env]; simp [lookup]
      rw [List.getElem?_map] at g
      rw [draw]
      split
      · rename_i v; simp [v] at g
      · rename_i v eq
        simp [eq] at g
        exact w _ _ _ _ e g j
  | lam t ih =>
    obtain ⟨_,c,τ,l,ok,range,env,w⟩ := chooseColour p h m r
    cases l with
    | @lam a _ _ b' _ ca ma u =>
      obtain ⟨P,x,k,q⟩ := ih u (by simp [Clean,ca]; exact h) (by simp [TrimEnv,ma]; exact m) range
      refine ⟨.lam P c,congrArg Term.lam x,⟨ok,k⟩,?_⟩
      intro X f E y e j
      simp only [draw,realHide,realPair,realTest,realTag,Tag.read,add_none,add_some]
      refine ⟨a.sub τ,b'.sub τ,.arr (a.sub τ) (b'.sub τ),
        subScope ca (range.proper (n := n)),rfl,?_,?_⟩
      · apply q
        · simp only [List.map_cons,List.map_map,Function.comp_def,lift3,add_some,add_none,env,e]
        · rfl
      · apply w
        · simp only [List.map_map,Function.comp_def,lift3,add_some,e]
        · rfl
        · exact j
  | app t u i j =>
    obtain ⟨a,c,τ,l,ok,range,env,w⟩ := chooseColour p h m r
    cases l with
    | @app _ _ d _ _ _ _ left right =>
      obtain ⟨P,x,k,q⟩ := i left h m range
      obtain ⟨R,v,o,s⟩ := j right h m range
      refine ⟨.app P R c,by rw [erase,x,v],⟨ok,k,o⟩,?_⟩
      intro X f E y e final
      simp only [draw,realHide,realPair,realTag,Tag.read,add_none,add_some]
      refine ⟨.arr (d.sub τ) (a.sub τ),d.sub τ,a.sub τ,rfl,?_,?_,?_⟩
      · apply q
        · simp only [List.map_map,Function.comp_def,lift3,add_some,env,e]
        · rfl
      · apply s
        · simp only [List.map_map,Function.comp_def,lift3,add_some,env,e]
        · rfl
      · apply w
        · simp only [List.map_map,Function.comp_def,lift3,add_some,e]
        · rfl
        · exact final

/-- Exactly the number of initial slots the term can read. -/
def slots : Term → Nat
  | .var i => i+1
  | .lam p => slots p - 1
  | .app p q => max (slots p) (slots q)

theorem cutEnv (h : Deriv n Γ t a) (le : slots t ≤ k) :
    Deriv n (Γ.take k) t a := by
  induction h generalizing k with
  | var e =>
    rw [slots] at le
    exact .var (by rw [List.getElem?_take]; simp [show _ < k from le,e])
  | lam c _ p =>
    rw [slots] at le
    exact .lam c (p (k := k+1) (by omega))
  | app _ _ i j =>
    rw [slots] at le
    exact .app (i (by omega)) (j (by omega))
  | gen g _ i =>
    exact .gen (fun a e => g a (List.mem_of_mem_take e)) (i le)
  | inst _ cost c i => exact .inst (i le) cost c

theorem enough (h : Deriv n Γ t a) : slots t ≤ Γ.length := by
  induction h with
  | var e => rw [slots]; exact (List.getElem?_eq_some_iff.mp e).choose
  | lam _ _ p => rw [slots]; simp only [List.length_cons] at p; omega
  | app _ _ i j => rw [slots]; omega
  | gen _ _ p | inst _ _ _ p => exact p

def outline (t : Term) (P : Coloured) : Layout (Option Nat) :=
  let E := (List.range (slots t)).map some
  checkAll (.scope 0) E ⊗ₗ P.draw 0 E none

/-- The only choice is one bounded letter per node of this very term. -/
def Colourable (n : Nat) (t : Term) :=
  ∃ P : Coloured, P.erase = t ∧ P.fits n ∧ Saturates (outline t P).graph

theorem rangeValues (Γ : List Ty) (e : k = Γ.length) (b : Ty) :
    ((List.range k).map some).map (add (fun i => Γ[i]?.getD (.atom 0)) b) = Γ := by
  apply List.ext_getElem
  · simp [e]
  · intro i h g
    simp [g]

theorem colouring (n : Nat) (t : Term) : Typable n t ↔ Colourable n t := by
  constructor
  · rintro ⟨Γ,a,c,h⟩
    let E := Γ.take (slots t)
    have d : Deriv n E t a := cutEnv h (Nat.le_refl _)
    have cl : Clean (.scope 0) E := fun v e => c v (List.mem_of_mem_take e)
    obtain ⟨q,p⟩ := normalize d cl
    have m : TrimEnv n (pruneEnv n E) := by
      intro v e
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp e
      exact pruned w
    let σ := fun _ : Nat => atom 0
    have r : Palette 0 σ := fun _ => ⟨0,Nat.le_refl _,rfl⟩
    obtain ⟨P,x,l,w⟩ := colourTree p (pruneClean cl) m r
    refine ⟨P,x,l,(passes _).mpr ?_⟩
    let Δ := (pruneEnv n E).map (sub σ)
    have len : slots t = Δ.length := by
      simp [Δ,E,Nat.min_eq_left (enough h)]
    let b := (prune n some a).sub σ
    let f := add (fun (i : Nat) => Δ[i]?.getD (.atom 0)) b
    have eq := rangeValues Δ len b
    refine ⟨f,?_⟩
    simp only [outline,realPair,realAll]
    refine ⟨?_,w f _ _ eq rfl⟩
    change Clean _ (((List.range _).map some).map f)
    rw [show ((List.range (slots t)).map some).map f = Δ from eq]
    intro v e
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp e
    exact subScope (pruneClean cl a j) (r.proper (n := n))
  · rintro ⟨P,rfl,l,s⟩
    obtain ⟨f,d⟩ := (passes _).mp s
    simp only [outline,realPair,realAll] at d
    exact ⟨_,_,d.1,Coloured.read l d.2⟩

end FrontierResearch
