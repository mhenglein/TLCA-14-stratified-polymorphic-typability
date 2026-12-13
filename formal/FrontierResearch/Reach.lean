import FrontierResearch.Matching

namespace FrontierResearch.Check
open Fact
variable {V : Type} {G : Graph V}

/-- true on a unary step and false on either binary step. -/
def branches : Fact V → List (V × V × Bool)
  | .tag v (.fork a b) => [(v,a,false),(v,b,false)]
  | .tag v (.box a) => [(v,a,true)]
  | _ => []

def arcs (G : Graph V) := G.flatMap branches

theorem traversed (m : (x,y,b) ∈ arcs G) : Edge G x y ∧
    ∀ g, Follow G g x → Follow G (if b then g.down else g) y := by
  obtain ⟨e,f,l⟩ := List.mem_flatMap.mp m
  unfold branches at l
  split at l
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at l
    rcases l with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨.left f,fun _ p => .left p f⟩
    · exact ⟨.right f,fun _ p => .right p f⟩
  · simp only [List.mem_singleton,Prod.mk.injEq] at l
    rcases l with ⟨rfl,rfl,rfl⟩
    exact ⟨.unary f,fun _ p => .unary p f⟩
  · contradiction

theorem arc (e : Edge G x y) : ∃ b, (x,y,b) ∈ arcs G := by
  cases e with
  | left m | unary m => exact ⟨_,List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩⟩
  | right m => exact ⟨_,List.mem_flatMap.mpr ⟨_,m,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

abbrev go (E : List (V × V × Bool)) (R s : List (V × V)) (p : V × V) :=
  ∃ a ∈ E, a.1 = p.1 ∧ ∃ b ∈ R, b.1 = a.2.1 ∧ (b.2 = p.2 ∨ (b.2,p.2) ∈ s)

variable [DecidableEq V]

def paths (d : Domain V) (G : Graph V) :=
  let E := arcs G
  let R := (matching d G).rows
  saturate (pairs d) (fun p => Down G p.1 p.2) (go E R) (by
    rintro s h ⟨x,y⟩ ⟨⟨u,v,b⟩,m,rfl,⟨w,z⟩,l,rfl,e⟩
    have edge := (traversed m).1
    have eq := (matchIff d G).mp l
    rcases e with rfl | rest
    · exact .one edge eq
    · exact .more edge eq (h _ rest))

theorem reaches (d : Domain V) (G : Graph V) : (x,y) ∈ (paths d G).rows ↔ Down G x y := by
  let m := paths d G
  refine ⟨m.sound _,?_⟩
  intro p
  induction p with
  | one e r =>
    obtain ⟨_,a⟩ := arc e
    exact m.closed _ (pairMem d _ _) ⟨_,a,rfl,_,(matchIff d G).mpr r,rfl,.inl rfl⟩
  | more e r _ h =>
    obtain ⟨_,a⟩ := arc e
    exact m.closed _ (pairMem d _ _) ⟨_,a,rfl,_,(matchIff d G).mpr r,rfl,.inr h⟩

end FrontierResearch.Check
