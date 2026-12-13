import FrontierResearch.ContactLocalLabel

namespace FrontierResearch.Contact.Local
open Msg Reply

/-- Used in proofs only. Empty replays cannot intercept again. -/
def price : Msg × Nat → Nat
  | (post _ (call ..),d) => 4 * 10^d - 1
  | (transmit ..,d) => 10 * 10^d - 1
  | (replay is _ _ _,d) => 10 * 10^d - (if is = [] then 2 else 1)
  | _ => 0

def potential (s : Tagged) := (s.map price).sum

theorem permPrice (h : s.Perm t) : potential s = potential t := by
  induction h with
  | nil => rfl
  | cons _ _ h => simp [potential] at *; exact h
  | swap => simp [potential]; omega
  | trans _ _ l r => exact l.trans r

theorem movePrice (s : Tagged) : potential (moved s) = potential s := by
  have e : price ∘ (fun (m,d) => (move m,d)) = price := by
    funext a
    obtain ⟨m,d⟩ := a
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [potential,moved,e]

theorem addPrice (s t : Tagged) : potential (s ++ t) = potential s + potential t := by simp [potential]

theorem headPrice (a) (s : Tagged) : potential (a::s) = price a + potential s :=
  by simp [potential]

theorem freeGuard (ks : List Nat) (xs : List Nat) :
    potential ((guard ks d xs).map (child j)) = 0 := by
  have p (i : Nat) : potential ((xs.map (probe i d)).map (child j)) = 0 := by
    induction xs <;> simp_all [potential,child,price]
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    change potential (((xs.map (probe i d)) ++ guard ks d xs).map (child j)) = 0
    rw [List.map_append,addPrice,p,ih]

theorem freeCarriers (ks : List Nat) :
    potential ((carriers ks).map (child j)) = 0 := by
  induction ks <;> simp_all [potential,carriers,child,price]

theorem linkPrice :
    10 * 10^j - 2 ≤ price (replay is x r y,j) ∧
    price (replay is x r y,j) ≤ 10 * 10^j - 1 := by
  rw [price]; split <;> omega

theorem twinPrice :
    potential ((twin is r a b c d).map (child j)) ≤ 2 * (10 * 10^j - 1) := by
  have l := (linkPrice (is := is) (x := a) (y := c) (r := r) (j := j)).2
  have u := (linkPrice (is := is) (x := b) (y := d) (r := r) (j := j)).2
  change potential [(replay is a r c,j),(replay is b r d,j)] ≤ _
  rw [headPrice,headPrice,show potential [] = 0 from rfl]
  omega

theorem meetingPrice :
    potential ((meeting ks is js f g a b c d []).map (child j)) < 4 * 10^(j+1) - 1 := by
  have l := @twinPrice is (cell ∘ f) (up a) (up b) 0 1 j
  have r := @twinPrice js (cell ∘ g) (up c) (up d) 0 1 j
  have := Nat.one_le_pow j 10 (by decide)
  simp only [meeting,List.map_append,List.map_nil,addPrice,freeGuard,freeCarriers,
    show potential [] = 0 from rfl,Nat.pow_succ]
  omega

theorem sendingPrice :
    potential ((sending n ks js x y []).map (child j)) < 10 * 10^(j+1) - 2 := by
  have l := @twinPrice ks cell 0 1 2 3 j
  have := Nat.one_le_pow j 10 (by decide)
  simp only [sending,List.map_append,List.map_nil,List.map_cons,addPrice,headPrice,
    freeGuard,show potential [] = 0 from rfl,child,price,Nat.pow_succ]
  omega

theorem copyingPrice :
    potential ((copying ks is r x y []).map (child j)) < 10 * 10^(j+1) - 2 := by
  have l := @twinPrice is (up ∘ r) 0 1 2 3 j
  have := Nat.one_le_pow j 10 (by decide)
  simp only [copying,List.map_append,List.map_nil,List.map_cons,addPrice,headPrice,
    freeGuard,show potential [] = 0 from rfl,child,price,Nat.pow_succ]
  omega

theorem drops (a : Answer n ks u m (erase t) r f)
    (h : label d t r = some b) : potential b < price (m,d) + potential t := by
  have p := Nat.one_le_pow d 10 (by decide)
  cases a with
  | meet =>
    rw [labelMeet] at h
    cases d with
    | zero => contradiction
    | succ j =>
      cases h
      rw [addPrice,movePrice,price]
      exact Nat.add_lt_add_right meetingPrice _
  | serve =>
    rw [labelSend] at h
    cases d with
    | zero => contradiction
    | succ j =>
      cases h
      rw [addPrice,movePrice,price]
      exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le sendingPrice (by omega)) _
  | calls =>
    rw [labelCopy] at h
    cases d with
    | zero => contradiction
    | succ j =>
      cases h
      rw [addPrice,movePrice]
      exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le copyingPrice linkPrice.1) _
  | absorb =>
    rw [label0] at h; cases h; rw [price]; omega
  | pass | release =>
    rw [label1] at h; cases h
    simp only [tag,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      headPrice,price]
    omega
  | intercept _ m =>
    have ne := List.ne_nil_of_mem m
    rw [label2] at h; cases h
    simp only [tag,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      headPrice,price,if_neg ne,if_true]
    omega
  | stars | echo =>
    rw [label2] at h; cases h
    simp only [tag,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      headPrice,price]
    split <;> omega

theorem smallerStep (e : next n s = some ys) (m : b ∈ ys) : potential b < potential s := by
  rw [next] at e
  cases a : find [] s with
  | none => simp only [a] at e; split at e <;> cases e; contradiction
  | some y =>
    obtain ⟨⟨u,d⟩,t,k⟩ := y
    rw [a] at e; cases e
    obtain ⟨_,_,w,h⟩ := allowed a m
    rw [permPrice (chosen a).1,headPrice]
    exact drops w h

end FrontierResearch.Contact.Local
