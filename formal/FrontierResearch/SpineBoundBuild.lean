import FrontierResearch.SpineBoundRead

namespace FrontierResearch.SpineBound
open Span Span.Tree Ty Term

def Wants (k n : Nat) (h : Fin m → Nat) (t : Tree m) (as : List Ty) :=
  ∀ j a, as[j]? = some a → needs n t j → a = base k (t.lengthAt k h-j-(k+1))

theorem start {h : Fin m → Nat} {i : Fin m} (pos : 2 ≤ n) (g : n ≤ h i)
    (d : Deriv n Γ f (supplier n k (h i))) (l : as.length ≤ h i)
    (v : Wants k n h (.slot i) as) (c : Clean (.scope 0) as) :
    Deriv n Γ f (row as (base k (h i-as.length))) := by
  cases as with
  | nil =>
    have a := useTail (as := []) pos g d (by simp) (by simp [Fixed]) (by simp [Clean])
    rw [row,List.length_nil,Nat.sub_zero]
    rw [firstArrow (by omega : 0 < h i)]
    exact a
  | cons a as =>
    have e : a = base k (h i-(k+1)) := v 0 a rfl (.inl rfl)
    rw [List.length_cons] at l
    rw [row,e,List.length_cons,show h i-(as.length+1)=h i-1-as.length by omega]
    apply useTail pos g d (by omega) _ (List.forall_mem_cons.mp c).2
    intro j b u p
    rw [show h i-1-j=h i-(j+1) by omega]
    exact v (j+1) b (by exact u) (.inr (by omega))

theorem more {h : Fin m → Nat} {f a : Tree m}
    (e : FitsMore k n h (.join f a)) (v : Wants k n h (.join f a) as) :
    Wants k n h f (base k (a.lengthAt k h)::as) := by
  intro j b u p
  cases j with
  | zero =>
    have z := e.2.2 (.inr p)
    rw [show b = base k (a.lengthAt k h) from (Option.some.inj u).symm,z]
    simp
  | succ j =>
    rw [v j b (by exact u) p,← dropOne e]
    simp

/-- Anticipate all the argument types at once. The type after
consuming them always returns to the simple sequence. -/
theorem read {h : Fin m → Nat} {t : Tree m} (pos : 2 ≤ n) (le : n ≤ k+1)
    (g : ∀ i, k+1 ≤ h i) (e : FitsMore k n h t)
    (c : Clean (.scope 0) Γ)
    (s : ∀ i, Γ[i.val+o]? = some (supplier n k (h i)))
    (l : as.length ≤ t.lengthAt k h) (v : Wants k n h t as) (u : Clean (.scope 0) as) :
    Deriv n Γ (t.term o) (row as (base k (t.lengthAt k h-as.length))) := by
  induction t generalizing as with
  | slot i => exact start pos (Nat.le_trans le (g i)) (.var (s i)) l v u
  | later t ih =>
    have eq : (later t).lengthAt k h = t.lengthAt k h + 1 := by
      simp only [lengthAt,result,Nat.add_assoc]
    rw [eq] at l
    rw [delayTerm,eq]
    cases as with
    | nil =>
      rw [row,List.length_nil,Nat.sub_zero,base]
      exact .lam (closed _ _) ((ih e (as := []) (Nat.zero_le _)
        (by simp [Wants]) u).shift c)
    | cons a as =>
      obtain ⟨ca,cu⟩ := List.forall_mem_cons.mp u
      rw [List.length_cons] at l
      rw [row,List.length_cons,Nat.succ_sub_succ]
      refine .lam ca ((ih e (by omega) ?_ cu).shift c)
      intro j b z q
      have w := v (j+1) b (by exact z) q
      rwa [eq,Nat.succ_sub_succ] at w
  | join f a x y =>
    have b := y e.2.1 (as := []) (Nat.zero_le _) (by simp [Wants]) (by simp [Clean])
    have w := dropOne e
    have d := x e.1 (by rw [List.length_cons,← w]; omega) (more e v)
      (List.forall_mem_cons.mpr ⟨closed _ _,u⟩)
    rw [row,List.length_cons,show f.lengthAt k h-(as.length+1) =
      (join f a).lengthAt k h-as.length by omega] at d
    exact .app d b

end FrontierResearch.SpineBound
