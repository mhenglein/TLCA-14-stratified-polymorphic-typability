import FrontierResearch.Reach

namespace FrontierResearch.Check
open Fact
variable {V : Type} {G : Graph V}

/-- Only the tests that could fail at this terminal. -/
def targets : Fact V → List Guard
  | .tag _ (.atom x) => [.fresh x]
  | .tag _ (.ref i) => (List.range (i+1)).map .scope
  | _ => []

def relevant (G : Graph V) := G.flatMap targets

theorem relevantBack (h : g.down ∈ relevant G) : g ∈ relevant G := by
  obtain ⟨t,m,h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  unfold targets at h ⊢
  split at h <;> rename_i a b <;> try contradiction
  all_goals cases g <;> simp_all [Guard.down] <;> omega

def testPairs (d : Domain V) (G : Graph V) := cross (relevant G) d.items Prod.mk

abbrev advance (G : Graph V) (E : List (V × V × Bool)) (R : List (V × V))
    (s : List (Guard × V)) (q : Guard × V) :=
  test q.1 q.2 ∈ G ∨
  ∃ p ∈ s, (q.1 = p.1 ∧ (p.2,q.2) ∈ R) ∨
    ∃ e ∈ E, e.1 = p.2 ∧ e.2.1 = q.2 ∧ q.1 = if e.2.2 then p.1.down else p.1

variable [DecidableEq V]

def traffic (d : Domain V) (G : Graph V) :=
  let E := arcs G
  let R := (matching d G).rows
  saturate (testPairs d G) (fun p => Follow G p.1 p.2)
    (advance G E R) (by
      rintro s h ⟨g,x⟩ r
      rcases r with f | ⟨⟨j,y⟩,m,r⟩
      · exact .start f
      have f : Follow G j y := h _ m
      rcases r with ⟨rfl,e⟩ | ⟨⟨a,b,w⟩,l,rfl,rfl,e⟩
      · exact .jump f ((matchIff d G).mp e)
      · rw [e]; exact (traversed l).2 _ f)

theorem follows (d : Domain V) (G : Graph V) (r : g ∈ relevant G) :
    (g,x) ∈ (traffic d G).rows ↔ Follow G g x := by
  let m := traffic d G
  refine ⟨m.sound _,?_⟩
  have key : ∀ {g v}, g ∈ relevant G →
      advance G (arcs G) (matching d G).rows m.rows (g,v) → (g,v) ∈ m.rows :=
    fun a => m.closed _ (inCross.mpr ⟨_,a,_,d.mem _,rfl⟩)
  intro p
  induction p with
  | start t => exact key r (.inl t)
  | jump _ q h => exact key r (.inr ⟨_,h r,.inl ⟨rfl,(matchIff d G).mpr q⟩⟩)
  | left _ t h =>
    exact key r (.inr ⟨_,h r,.inr ⟨_,List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩,rfl,rfl,rfl⟩⟩)
  | right _ t h =>
    exact key r (.inr ⟨_,h r,.inr ⟨_,List.mem_flatMap.mpr
      ⟨_,t,List.mem_cons_of_mem _ List.mem_cons_self⟩,rfl,rfl,rfl⟩⟩)
  | unary _ t h =>
    exact key r (.inr ⟨_,h (relevantBack r),.inr
      ⟨_,List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩,rfl,rfl,rfl⟩⟩)

end FrontierResearch.Check
