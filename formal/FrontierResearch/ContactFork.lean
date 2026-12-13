import FrontierResearch.ContactChoice

namespace FrontierResearch.Contact
open Msg Reply

/-- A probe at the source distinguishes two otherwise identical requests. -/
def panel (k : Nat) := [post 1 (token 1),probe k 0 0]
def sample := replay [0] 0 (fun _ => 1) 1
def plain (k : Nat) := post 0 (token 1) :: post 1 (token 1) :: panel k
def keyed (k : Nat) := post 0 (token 0) :: replay [] 1 id 1 :: panel k

theorem alternatives (k n : Nat) (ks : List Nat) :
    Challenge none sample (panel k) ∧
    Answer n ks none sample (panel k) (plain k) id ∧
    Answer n ks none sample (panel k) (keyed k) id := by
  have empty : ∀ i, Shows (panel k) 0 (.name i) := by simp [Shows,panel]
  exact ⟨.copy (.inr ⟨_,List.mem_cons_self⟩),
    .echo ⟨empty _,by simp [Shows,panel,signal]⟩ (by decide),
    .intercept (empty _) (by simp)⟩

theorem keepHit (p : post x (token i) ∈ m :: t) (q : probe i 0 x ∈ m :: t)
    (a : Answer n ks u m t b f) : post (f x) (token i) ∈ b ∧ probe i 0 (f x) ∈ b := by
  cases a <;> simp only [List.mem_cons,Msg.post.injEq,reduceCtorEq,and_false,
    false_or] at p q
  all_goals first
    | exact ⟨p,q⟩
    | exact ⟨List.mem_cons_of_mem _ p,List.mem_cons_of_mem _ q⟩
    | exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)⟩
    | (have a := List.mem_map_of_mem (f := move) p
       have z := List.mem_map_of_mem (f := move) q
       simp only [move] at a z
       simp [meeting,copying,sending,a,z])

theorem fatal (p : post x (token i) ∈ s) (q : probe i 0 x ∈ s) (h : Finishes n [] s) : False := by
  generalize e : ([] : List Job) = jobs at h
  induction h generalizing x with
  | done f => exact f.probes q (.hit p)
  | enter r =>
    subst_vars
    have z := r.length_eq
    simp at z
  | contact perm _ _ a _ ih =>
    obtain ⟨u,w⟩ := keepHit (perm.mem_iff.mp p) (perm.mem_iff.mp q) a
    subst_vars
    exact ih u w rfl

def settled (i k : Nat) : Board :=
  [post 1 (token 1), post 1 (token 1), post 0 (token i), post 1 (token 1), probe k 0 0]

theorem tokensQuiet (h : i ≠ k) (d : Board) (p : d = plain k ∧ i = 1 ∨ d = settled i k) :
    Quiet d := by
  have noCall : ∀ {x ks a b}, post x (call ks a b) ∉ d := by
    rcases p with ⟨rfl,rfl⟩ | rfl <;> simp [plain,panel,settled]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    constructor
    intro y m
    cases m <;> exact (noCall (by assumption)).elim
  · intro j b x m l
    cases l with
    | left q | right q => exact (noCall q).elim
    | hit g =>
      rcases p with ⟨rfl,rfl⟩ | rfl <;> simp [plain,panel,settled] at m g <;>
        obtain ⟨rfl,rfl⟩ := m <;> simp_all
  · intro x u v m z
    rcases p with ⟨rfl,rfl⟩ | rfl <;> simp [plain,panel,settled] at m z <;>
      rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
  · rcases p with ⟨rfl,rfl⟩ | rfl <;> simp [plain,panel,settled]
  · rcases p with ⟨rfl,rfl⟩ | rfl <;> simp [plain,panel,settled]

theorem opposite :
    (Finishes 2 [] (plain 0) ∧ ¬ Finishes 2 [] (keyed 0)) ∧
    (Finishes 2 [] (keyed 1) ∧ ¬ Finishes 2 [] (plain 1)) := by
  refine ⟨⟨.done (tokensQuiet (i := 1) (k := 0) (by decide) _ (.inl ⟨rfl,rfl⟩)),?_⟩,?_,?_⟩
  · exact fatal (x := 0) (i := 0) (by simp [keyed]) (by simp [keyed,panel])
  · have size : Size 2 [2,3] := ⟨by decide,rfl⟩
    have g : Both (post 0 (token 0) :: panel 1) 1 1 (.name 1) := by simp [Both,Shows,panel,signal]
    apply Finishes.contact (List.Perm.swap _ _ _) (.copy (.inr ⟨token 1,by simp [panel]⟩))
      size (.echo g (by simp))
    apply Finishes.done
    exact tokensQuiet (i := 0) (k := 1) (by decide) _ (.inr rfl)
  · exact fatal (x := 0) (i := 1) (by simp [plain]) (by simp [plain,panel])

end FrontierResearch.Contact
