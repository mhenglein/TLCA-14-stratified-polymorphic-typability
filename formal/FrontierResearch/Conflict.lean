import FrontierResearch.Tests
namespace FrontierResearch.Check
open Fact
variable {V : Type}

def labels (G : Graph V) := G.flatMap fun e =>
  match e with
  | .tag v a => [(v,a)]
  | .test _ _ => []

theorem labelsMem {G : Graph V} : (v,a) ∈ labels G ↔ tag v a ∈ G := by
  constructor
  · intro m
    obtain ⟨e,h,k⟩ := List.mem_flatMap.mp m
    cases e with
    | test => contradiction
    | tag =>
      simp at k
      rcases k with ⟨rfl,rfl⟩
      exact h
  · exact fun m => List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩

abbrev conflict (lab : List (V × Tag V)) (items : List V) (eqs desc : List (V × V))
    (flows : List (Guard × V)) :=
  (∃ a ∈ lab, ∃ b ∈ lab, (a.1,b.1) ∈ eqs ∧
    a.2.rename (fun _ => ()) ≠ b.2.rename (fun _ => ())) ∨
  (∃ v ∈ items, (v,v) ∈ desc) ∨
  ∃ a ∈ lab, ∃ g ∈ targets (.tag a.1 a.2), (g,a.1) ∈ flows

variable [DecidableEq V]

def blocked (d : Domain V) (G : Graph V) :=
  let L := labels G
  let R := (matching d G).rows
  let P := (paths d G).rows
  let F := (traffic d G).rows
  decide (conflict L d.items R P F)

theorem blockedIff (d : Domain V) (G : Graph V) : blocked d G = true ↔ Blocked G := by
  simp only [blocked,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨v,a⟩,l,⟨w,b⟩,r,e,h⟩ | ⟨_,_,q⟩ | ⟨⟨v,a⟩,l,g,t,h⟩)
    · exact .clash (labelsMem.mp l) ((matchIff d G).mp e) (labelsMem.mp r) h
    · exact .cycle ((reaches d G).mp q)
    · have z := (traffic d G).sound _ h
      have lab := labelsMem.mp l
      change g ∈ targets (.tag v a) at t
      cases a with
      | atom x =>
        obtain rfl : g = .fresh x := List.mem_singleton.mp t
        exact .colour z lab
      | ref i =>
        obtain ⟨j,m,rfl⟩ := List.mem_map.mp t
        exact .escape z lab (Nat.le_of_lt_succ (List.mem_range.mp m))
      | box | fork => contradiction
  · intro b
    cases b with
    | clash l e r h =>
      exact .inl ⟨_,labelsMem.mpr l,_,labelsMem.mpr r,(matchIff d G).mpr e,h⟩
    | cycle q => exact .inr (.inl ⟨_,d.mem _,(reaches d G).mpr q⟩)
    | @colour x v s l =>
      have r : Guard.fresh x ∈ relevant G := List.mem_flatMap.mpr ⟨_,l,List.mem_cons_self⟩
      exact .inr (.inr ⟨_,labelsMem.mpr l,_,List.mem_cons_self,(follows d G r).mpr s⟩)
    | @escape n v i s l h =>
      have t : Guard.scope n ∈ targets (tag v (.ref i)) :=
        List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩
      have r : Guard.scope n ∈ relevant G := List.mem_flatMap.mpr ⟨_,l,t⟩
      exact .inr (.inr ⟨_,labelsMem.mpr l,_,t,(follows d G r).mpr s⟩)

/-- Deduplication affects performance only. All printed sites remain. -/
def printed (G : Graph V) : Domain (Site G) :=
  ⟨(sites G).eraseDups, fun v => List.mem_eraseDups.mpr (allSites G v)⟩

/-- Number sites once. The inner equality of a layout can traverse
many nested sums. All subsequent comparisons are on these numbers. -/
def number (d : Domain V) (x : V) : Fin d.items.length :=
  ⟨d.items.idxOf x,List.idxOf_lt_length_of_mem (d.mem x)⟩

def range (n : Nat) : Domain (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

theorem renumber (d : Domain V) (G : Graph V) :
    Blocked (G.map (Fact.rename (number d))) ↔ Blocked G := by
  have e : ∀ f : V → Ty, (fun i : Fin d.items.length => f d.items[i]) ∘ number d = f := by
    intro f
    funext x
    exact congrArg f (List.getElem_idxOf (List.idxOf_lt_length_of_mem (d.mem x)))
  suffices h : (¬ Blocked (G.map (Fact.rename (number d)))) ↔ ¬ Blocked G by
    exact ⟨fun p => Classical.byContradiction (fun q => (h.mpr q) p),
      fun q => Classical.byContradiction (fun p => (h.mp p) q)⟩
  rw [← direct,← direct,clear,clear,← walkCriterion,← walkCriterion]
  change Saturates _ ↔ Saturates G
  rw [saturation,saturation]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(transport _ _ _).mp h⟩
  · rintro ⟨f,h⟩
    refine ⟨fun i => f d.items[i], (transport _ _ _).mpr ?_⟩
    rwa [e]

def fails (G : Graph V) :=
  let d := printed G
  blocked (range d.items.length) ((restrictGraph G).map (Fact.rename (number d)))

theorem failsIff (G : Graph V) : fails G = true ↔ Blocked (restrictGraph G) :=
  (blockedIff _ _).trans (renumber (printed G) _)

end FrontierResearch.Check
