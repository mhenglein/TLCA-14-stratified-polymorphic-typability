import FrontierResearch.JointSupplyBands

namespace FrontierResearch.JointSupply.Balance
open MixedLower

abbrev LongEnough (n : Nat) (r : Nat → Nat) := ∀ i, i < 3 → n ≤ r i+1

def last (r : Nat → Nat) : Series :=
  ⟨r 1+1+(r 2+1),fun d k => d = 0 ∧ k = r 2,fun _ => False⟩

/-- The common suffix has a copy of Y at the arity of X.
Each initial row uses one index at zero. The result keeps both. -/
def band (r : Nat → Nat) (keys : Nat → Prop) (flag : Prop) : Series :=
  ⟨(last r).height + (r 0+1),
    fun d k => (d = 0 ∧ ∃ i, keys i ∧ k = r i) ∨ (d = r 0+1 ∧ k = r 2),
    fun d => d = 0 ∧ flag⟩

def slotsAt (r : Nat → Nat) (f : Prop) (i : Fin 3) : Series :=
  if i.val = 2 then last r else band r (· = i.val) (i.val = 0 ∧ f)

def unionRow (r : Nat → Nat) := band r (· < 2) False

theorem validLast (l : LongEnough n r) : Valid n (last r) := by
  constructor
  · rintro d k ⟨rfl,rfl⟩
    exact ⟨l 2 (by decide),by simp [last]⟩
  · exact fun _ _ _ _ _ p => p.elim

theorem validBand {keys : Nat → Prop} {flag : Prop}
    (l : LongEnough n r) (small : ∀ i, keys i → i < 2)
    (one : flag → ∀ i j, keys i → keys j → i = j) :
    Valid n (band r keys flag) := by
  constructor
  · rintro d k (⟨rfl,i,h,rfl⟩|⟨rfl,rfl⟩)
    · have := small i h
      refine ⟨l i (by omega),?_⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [band,last] <;> omega
    · exact ⟨l 2 (by decide),by simp only [band,last]; omega⟩
  · rintro d k j h g ⟨rfl,f⟩
    simp only [band,Nat.zero_ne_add_one,false_and,or_false,true_and] at h g
    obtain ⟨i,p,rfl⟩ := h
    obtain ⟨t,w,rfl⟩ := g
    rw [one f i t p w]

theorem seedRows (l : LongEnough n r) (f : Prop) : Seed n r (slotsAt r f) := by
  intro i
  rw [slotsAt]
  split
  next e => exact ⟨validLast l,rfl,congrArg r e⟩
  next e =>
    refine ⟨validBand l (by intro j h; change j = i.val at h; omega) ?_,
      .inl ⟨rfl,i.val,rfl,rfl⟩⟩
    exact fun _ _ _ a b => a.trans b.symm

theorem linkBand (pos : 2 ≤ n) (r : Nat → Nat) (i : Fin 3) (e : i.val < 2) :
    Link n (slotsAt r False i) (unionRow r) := by
  rw [slotsAt,if_neg (show i.val ≠ 2 by omega)]
  refine ⟨rfl,?_,?_,?_⟩
  · rintro d k (⟨h,j,p,q⟩|z)
    · exact .inl ⟨h,j,p.symm ▸ e,q⟩
    · exact .inr z
  · rintro d k g (⟨h,_⟩|z)
    · omega
    · exact .inr z
  · simp [unionRow,band]

theorem first (pos : 2 ≤ n) (l : LongEnough n r) (j) :
    Read n (slotsAt r False) (trialGraph j j j) (unionRow r) :=
  trialRead (validBand l (fun _ i => i) (fun f => f.elim)) (validLast l)
    (linkBand pos r 0 (by decide)) (linkBand pos r 1 (by decide))
    ⟨0,r 0,.inl ⟨rfl,0,by decide,rfl⟩⟩ j

theorem second (l : LongEnough n r) :
    Read n (slotsAt r True) probeGraph ((slotsAt r True 0).drop 1) := by
  have g := seedRows l True
  apply Read.join (MixedBuild.dropValid (g 0).1 _) (.slot (g 0).1 (Link.refl ..))
    (.slot (g 2).1 (Link.refl ..)) (Link.refl ..)
  intro k h
  change (band r (· = 0) (0 = 0 ∧ True)).hit 0 k at h
  simp [band] at h
  subst k
  refine ⟨⟨rfl,rfl,True.intro⟩,?_⟩
  change Link n (last r) ((band r (· = 0) (0 = 0 ∧ True)).drop (r 0+1))
  constructor <;> simp [Series.drop,band,last]

end FrontierResearch.JointSupply.Balance
