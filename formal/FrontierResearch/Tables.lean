import FrontierResearch.Criterion
import FrontierResearch.Low
namespace FrontierResearch
open Fact

/-- A finite algebra. A link (S,a,b) permits a to reach b whenever
    the entire stack lies in S. Identity links are implicit. -/
structure Table (V : Type) where
  roots : List V
  forks : List (V × V × V)
  links : List (List V × V × V)

variable {V : Type}

namespace Table
variable [DecidableEq V]

def row (T : Table V) (E : List V) (a : V) : List V :=
  a :: T.links.flatMap fun (S,x,y) =>
    if x = a ∧ E.all (fun v => decide (v ∈ S)) then [y] else []

/-- Executable on finite tables. No types, edits, search fuel or proof inputs. -/
def run (T : Table V) : Term → List V → List V
  | .var i, E => E[i]?.toList.flatMap (T.row E)
  | .lam t, E => T.forks.flatMap fun (v,u,a) =>
      if u ∈ T.roots ∧ a ∈ T.run t (u :: E) then T.row E v else []
  | .app l r, E =>
    let X := T.run l E
    let Y := T.run r E
    T.forks.flatMap fun (v,u,w) =>
      if v ∈ X ∧ u ∈ Y then T.row E w else []

theorem row_iff {T : Table V} : b ∈ T.row E a ↔
    b = a ∨ ∃ S, (S,a,b) ∈ T.links ∧ E ⊆ S := by
  simp only [row, List.mem_cons, List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨S,x,y⟩,h,p⟩
    dsimp at p
    split at p
    · rename_i q
      obtain ⟨rfl,e⟩ := q
      simp at p e
      subst y
      exact ⟨S,h,fun {_} hv => e _ hv⟩
    · contradiction
  · rintro ⟨S,h,p⟩
    refine ⟨(S,a,b),h,?_⟩
    have e : ∀ v ∈ E, v ∈ S := fun _ hv => p hv
    simp
    exact e
end Table

def roots (G : Graph V) : List V := G.filterMap fun
  | .test (.scope 0) v => some v
  | _ => none

def forks (G : Graph V) := G.filterMap fun
  | .tag v (.fork u a) => some (v,u,a)
  | _ => none

def keys (G : Graph V) := G.map fun
  | .test _ v | .tag v _ => v

@[simp] theorem inRoots {G : Graph V} : v ∈ roots G ↔ test (.scope 0) v ∈ G := by
  rw [roots, List.mem_filterMap]
  constructor
  · rintro ⟨e,h,p⟩
    split at p <;> simp_all
  · exact fun h => ⟨_,h,rfl⟩

@[simp] theorem inForks {G : Graph V} : (v,u,a) ∈ forks G ↔ tag v (.fork u a) ∈ G := by
  rw [forks, List.mem_filterMap]
  constructor
  · rintro ⟨e,h,p⟩
    split at p <;> simp_all
  · exact fun h => ⟨_,h,rfl⟩

theorem roots_iff {E : List V} : E ⊆ roots G ↔ tests (.scope 0) E ⊆ G := by
  simp [List.subset_def, tests]

def subsets : List V → List (List V)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

theorem sub_filter (p : V → Bool) (l : List V) : l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons x xs i =>
    rw [List.filter_cons, subsets]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem i)
    · exact List.mem_append_left _ i

/-- Specification of a precomputed row. Its construction does not read a term. -/
def Link (n : Nat) (G : Graph V) (S : List V) (a b : V) :=
  ∃ K, Wire n S a b K ∧ K ⊆ G

theorem Link.restrict {S E : List V} (h : Link n G S a b) (sub : E ⊆ S) :
    Link n G E a b := by
  obtain ⟨K,w,k⟩ := h
  induction w with
  | stop => exact ⟨[],.stop,by simp⟩
  | push _ p i =>
    simp only [List.cons_subset, List.append_subset] at k
    obtain ⟨L,u,l⟩ := i k.2.2.1.2
    have t : tests _ E ⊆ G := (List.map_subset _ sub).trans k.2.2.1.1
    exact ⟨_,.push u p, by simp only [List.cons_subset,List.append_subset]; exact ⟨k.1,k.2.1,⟨t,l⟩,k.2.2.2⟩⟩
  | pop _ p le i =>
    simp only [List.cons_subset, List.append_subset] at k
    obtain ⟨L,u,l⟩ := i k.2.2.1
    exact ⟨_,.pop u p le, by simp only [List.cons_subset,List.append_subset]; exact ⟨k.1,k.2.1,l,k.2.2.2⟩⟩

theorem tagKey {G : Graph V} (h : tag v t ∈ G) : v ∈ keys G :=
  List.mem_map_of_mem (f := fun e => match e with
    | Fact.test _ w | .tag w _ => w) h

theorem testKey {G : Graph V} (h : test g v ∈ G) : v ∈ keys G :=
  List.mem_map_of_mem (f := fun e => match e with
    | Fact.test _ w | .tag w _ => w) h

theorem Mask.key {G : Graph V} (m : Mask u g d k a b H) (h : H ⊆ G) (e : u ∈ keys G) :
    b ∈ keys G := by
  cases m with
  | hit => exact e
  | skip => exact testKey (List.cons_subset.mp h).1
  | fork | box => exact tagKey (List.cons_subset.mp (List.cons_subset.mp h).2).1

theorem Link.ends {G : Graph V} (h : Link n G E a b) :
    b = a ∨ a ∈ keys G ∧ b ∈ keys G := by
  obtain ⟨K,w,k⟩ := h
  induction w with
  | stop => exact .inl rfl
  | push _ p i =>
    simp only [List.cons_subset, List.append_subset] at k
    have m := p.key k.2.2.2 (tagKey k.1)
    have e := i k.2.2.1.2
    exact .inr ⟨e.elim (fun eq => eq ▸ m) And.left, tagKey k.2.1⟩
  | pop _ p _ i =>
    simp only [List.cons_subset, List.append_subset] at k
    have m := tagKey k.2.1
    have e := i k.2.2.1
    exact .inr ⟨e.elim (fun eq => eq ▸ m) And.left, p.key k.2.2.2 (testKey k.1)⟩

noncomputable def compile (n : Nat) (G : Graph V) : Table V := by
  classical
  exact ⟨roots G, forks G, (subsets (roots G)).flatMap fun S =>
    (keys G).flatMap fun a => (keys G).flatMap fun b =>
      if Link n G S a b then [(S,a,b)] else []⟩

theorem links_iff {G : Graph V} :
    (S,a,b) ∈ (compile n G).links ↔
    S ∈ subsets (roots G) ∧ a ∈ keys G ∧ b ∈ keys G ∧ Link n G S a b := by
  classical
  simp only [compile, List.mem_flatMap]
  constructor
  · rintro ⟨T,h,x,i,y,j,p⟩
    split at p
    · simp at p
      obtain ⟨rfl,rfl,rfl⟩ := p
      exact ⟨h,i,j,by assumption⟩
    · contradiction
  · rintro ⟨h,i,j,p⟩
    exact ⟨S,h,a,i,b,j,by simp [p]⟩

variable [DecidableEq V]

theorem row_exact {G : Graph V} (e : E ⊆ roots G) :
    b ∈ (compile n G).row E a ↔ Link n G E a b := by
  rw [Table.row_iff]
  constructor
  · rintro (rfl | ⟨S,h,p⟩)
    · exact ⟨[],.stop,by simp⟩
    · exact (links_iff.mp h).2.2.2.restrict p
  · intro h
    rcases h.ends with eq | ⟨i,j⟩
    · exact .inl eq
    let S := (roots G).filter fun v => decide (v ∈ E)
    have s : S ⊆ E := by simp [S, List.subset_def]
    have l : E ⊆ S := by
      intro v hv
      exact List.mem_filter.mpr ⟨e hv,by simp [hv]⟩
    exact .inr ⟨S,links_iff.mpr ⟨sub_filter _ _,i,j,h.restrict s⟩,l⟩

theorem run_var {T : Table V} : a ∈ T.run (.var i) E ↔
    ∃ v, E[i]? = some v ∧ a ∈ T.row E v := by
  simp [Table.run]

theorem run_lam {T : Table V} : b ∈ T.run (.lam t) E ↔
    ∃ v u a, (v,u,a) ∈ T.forks ∧ u ∈ T.roots ∧ a ∈ T.run t (u :: E) ∧ b ∈ T.row E v := by
  simp only [Table.run, List.mem_flatMap]
  constructor
  · rintro ⟨⟨v,u,a⟩,h,p⟩
    dsimp at p
    split at p
    · rename_i q
      exact ⟨v,u,a,h,q.1,q.2,p⟩
    · contradiction
  · rintro ⟨v,u,a,h,i,j,k⟩
    exact ⟨(v,u,a),h,by simp [i,j,k]⟩

theorem run_app {T : Table V} : b ∈ T.run (.app l r) E ↔
    ∃ v u w, (v,u,w) ∈ T.forks ∧ v ∈ T.run l E ∧ u ∈ T.run r E ∧ b ∈ T.row E w := by
  simp only [Table.run, List.mem_flatMap]
  constructor
  · rintro ⟨⟨v,u,w⟩,h,p⟩
    dsimp at p
    split at p
    · rename_i q
      exact ⟨v,u,w,h,q.1,q.2,p⟩
    · contradiction
  · rintro ⟨v,u,w,h,i,j,k⟩
    exact ⟨(v,u,w),h,by simp [i,j,k]⟩

theorem table_exact {G : Graph V} (e : E ⊆ roots G) :
    b ∈ (compile n G).run t E ↔ ∃ H, Draw n E t b H ∧ H ⊆ G := by
  induction t generalizing E b with
  | var i =>
    rw [run_var]
    constructor
    · rintro ⟨v,h,p⟩
      obtain ⟨K,w,k⟩ := (row_exact e).mp p
      exact ⟨K,⟨v,h,w⟩,k⟩
    · rintro ⟨K,d,k⟩
      obtain ⟨v,h,w⟩ := d
      exact ⟨v,h,(row_exact e).mpr ⟨K,w,k⟩⟩
  | lam t ih =>
    rw [run_lam]
    constructor
    · rintro ⟨v,u,a,h,i,j,k⟩
      obtain ⟨H,p,l⟩ := (ih (List.cons_subset.mpr ⟨i,e⟩)).mp j
      obtain ⟨K,w,m⟩ := (row_exact e).mp k
      refine ⟨_,⟨u,a,v,H,K,p,w,rfl⟩,?_⟩
      simp only [List.cons_subset,List.append_subset]
      exact ⟨inRoots.mp i,inForks.mp h,l,m⟩
    · rintro ⟨L,p,l⟩
      obtain ⟨u,a,v,H,K,q,w,rfl⟩ := p
      simp only [List.cons_subset,List.append_subset] at l
      have i := inRoots.mpr l.1
      exact ⟨v,u,a,inForks.mpr l.2.1,i,(ih (List.cons_subset.mpr ⟨i,e⟩)).mpr ⟨H,q,l.2.2.1⟩,
        (row_exact e).mpr ⟨K,w,l.2.2.2⟩⟩
  | app l r i j =>
    rw [run_app]
    constructor
    · rintro ⟨v,u,w,h,f,x,y⟩
      obtain ⟨H,p,a⟩ := (i e).mp f
      obtain ⟨J,q,c⟩ := (j e).mp x
      obtain ⟨K,s,d⟩ := (row_exact e).mp y
      refine ⟨_,⟨v,u,w,H,J,K,p,q,s,rfl⟩,?_⟩
      simp only [List.cons_subset,List.append_subset]
      exact ⟨inForks.mp h,⟨a,c⟩,d⟩
    · rintro ⟨L,p,k⟩
      obtain ⟨v,u,w,H,J,K,q,s,z,rfl⟩ := p
      simp only [List.cons_subset,List.append_subset] at k
      exact ⟨v,u,w,inForks.mpr k.1,(i e).mpr ⟨H,q,k.2.1.1⟩,(j e).mpr ⟨J,s,k.2.1.2⟩,
        (row_exact e).mpr ⟨K,z,k.2.2⟩⟩

/-- The family of finite tables depends only on n. -/
def Recognized (n : Nat) (t : Term) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (E : List V),
    Good G ∧ E ⊆ roots G ∧ (compile n G).run t E ≠ []

theorem finiteTables (n : Nat) (t : Term) : Typable n t ↔ Recognized n t := by
  constructor
  · rintro ⟨Γ,a,c,h⟩
    obtain ⟨G,d,m⟩ := decorate h c
    let F := tests (.scope 0) Γ ++ G
    have s : Γ ⊆ roots F := roots_iff.mpr (fun {_} he => List.mem_append_left _ he)
    have aG : Good F := extractGraph (by simp [F,models_tests,m]; exact c)
    have u : a ∈ (compile n F).run t Γ :=
      (table_exact s).mpr ⟨G,d,fun {_} he => List.mem_append_right _ he⟩
    exact ⟨Ty,inferInstance,F,Γ,aG,s,by intro e; rw [e] at u; contradiction⟩
  · rintro ⟨V,dec,G,E,⟨_,_,_,p⟩,e,h⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨H,d,k⟩ := (table_exact e).mp ha
    obtain ⟨f,m⟩ := p.solve
    exact ⟨_,_,models_tests.mp (fun _ l => m _ (roots_iff.mp e l)),
      d.sound (f := f) (fun _ l => m _ (k l))⟩

theorem tableControl : Recognized 2 (.app dup ident) ∧ ¬ Recognized 1 (.app dup ident) :=
  ⟨(finiteTables _ _).mp orderTwo, fun h => belowTwo (Nat.le_refl 1) ((finiteTables _ _).mpr h)⟩

/-- A small fragment of the table for D I. Port 0 is available as
    the domain of D, port 3 as the domain of I. -/
def small (n : Nat) : Table Nat :=
  ⟨[0,3], [(1,3,3),(2,0,0)], [([],1,0)] ++
    if 2 ≤ n then [([0,3],0,2)] else []⟩

theorem runExamples :
    0 ∈ (small 2).run (.app dup ident) [] ∧
    (small 1).run (.app dup ident) [] = [] ∧
    (small 2).run (.var 0) [] = [] ∧
    2 ∈ (small 2).run (.var 1) [0,0] ∧
    0 ∉ (small 2).row [3] 1 := by decide

theorem strictTwo : Accepts 2 (.app dup ident) ∧ ¬ Accepts 1 (.app dup ident) :=
  ⟨(characterize _ _).mp orderTwo, fun h => belowTwo (Nat.le_refl 1) (reconstruct h)⟩

end FrontierResearch
