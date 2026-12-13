import FrontierResearch.Direct
namespace FrontierResearch
open Fact
variable {V : Type}

/-- Only endpoints explicitly printed in the link list can be visited. -/
def endpoints : Fact V → List V
  | .tag a (.fork x y) => [a,x,y]
  | .tag a (.box x) => [a,x]
  | .tag a _ | .test _ a => [a]

def visible (G : Graph V) := G.flatMap endpoints
abbrev Site (G : Graph V) := {v // v ∈ visible G}

def sites (G : Graph V) : List (Site G) := (visible G).attach

theorem allSites (G : Graph V) (v : Site G) : v ∈ sites G := by simp [sites]

theorem siteBound (G : Graph V) : (sites G).length ≤ 3 * G.length := by
  have len : (sites G).length = (visible G).length := List.length_attach
  rw [len,visible]
  clear len
  induction G with
  | nil => simp
  | cons e l i =>
    have h : (endpoints e).length ≤ 3 := by
      cases e with
      | test => simp [endpoints]
      | tag v t => cases t <;> simp [endpoints]
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

def inside (G : Graph V) {e : Fact V} (h : e ∈ G) (v : V) (q : v ∈ endpoints e) : Site G :=
  ⟨v,List.mem_flatMap.mpr ⟨e,h,q⟩⟩

def pinFact (G : Graph V) (e : Fact V) (h : e ∈ G) : Fact (Site G) :=
  match e with
  | .test g v => .test g (inside G h v (by simp [endpoints]))
  | .tag v (.atom x) => .tag (inside G h v (by simp [endpoints])) (.atom x)
  | .tag v (.ref i) => .tag (inside G h v (by simp [endpoints])) (.ref i)
  | .tag v (.box b) => .tag (inside G h v (by simp [endpoints])) (.box (inside G h b (by simp [endpoints])))
  | .tag v (.fork a b) => .tag (inside G h v (by simp [endpoints]))
      (.fork (inside G h a (by simp [endpoints])) (inside G h b (by simp [endpoints])))

def restrictGraph (G : Graph V) : Graph (Site G) :=
  G.attach.map fun e => pinFact G e.val e.property

theorem restore (G : Graph V) :
    (restrictGraph G).map (Fact.rename Subtype.val) = G := by
  unfold restrictGraph
  rw [List.map_map]
  refine Eq.trans (b := G.attach.map Subtype.val) (List.map_congr_left ?_) (by simp)
  rintro ⟨e,h⟩ _
  cases e with
  | test => rfl
  | tag a t => cases t <;> rfl

theorem finiteSupport (G : Graph V) :
    clear G ↔ ¬ Blocked (restrictGraph G) := by
  rw [← direct,clear,clear,← walkCriterion,← walkCriterion]
  change Saturates G ↔ Saturates (restrictGraph G)
  rw [saturation,saturation]
  have key (f : V → Ty) : Models f G ↔ Models (f ∘ Subtype.val) (restrictGraph G) := by
    simpa only [restore] using transport Subtype.val f (restrictGraph G)
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(key f).mp h⟩
  · classical
    rintro ⟨g,h⟩
    let f := fun v => if e : v ∈ visible G then g ⟨v,e⟩ else Ty.atom 0
    have eq : f ∘ Subtype.val = g := by
      funext v; simp [f,v.property]
    exact ⟨f,(key f).mpr (by rwa [eq])⟩

/-- Matched walks on finite sites, with no quotient or external witness.
This tests the coloured term alone. -/
def obstruction (t : Term) (p : Coloured) :=
  Blocked (restrictGraph (outline t p).graph)

theorem structural (n : Nat) (t : Term) :
    Typable n t ↔ ∃ p ∈ paintings n t, ¬ obstruction t p := by
  simp only [finiteWalks,finiteSupport,obstruction]

theorem obstructionCover (n : Nat) (t : Term) :
    ¬ Typable n t ↔ ∀ p ∈ paintings n t, obstruction t p := by
  classical
  simp [structural]

end FrontierResearch
