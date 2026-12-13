import FrontierResearch.WordBlock

namespace FrontierResearch.Word
open Term Silent Binding

def Valid (h d : Nat) (a : Nat → Nat) := ∀ q, q < d → a q < h

/-- Under h+1 lambdas, slot h is the head and receives d variables. -/
def word (h d : Nat) (a : Nat → Nat) :=
  wrap (h+1) (give d (.var h) (fun q => .var (a q)))

def entry (j l : Nat) := if l = j then dup else ident

/-- The first argument picks position i. Only slot j receives D. -/
def offer (h d i j l : Nat) : Term :=
  if l = h then wrap d (.var i) else entry j l

def readAt (h d i j : Nat) :=
  Term.lam (.app (give (h+1) (.var 0) (offer h d i j)) dup)

theorem wrapped (e : Scoped (b+r) t) : Scoped b (wrap r t) := by
  induction r generalizing b with
  | zero => exact e
  | succ r ih => exact ih (b := b+1) (by rwa [show b+1+r = b+(r+1) by omega])

theorem giveScoped (g : Scoped b t) (c : ∀ i, i < r → Scoped b (u i)) :
    Scoped b (give r t u) := by
  induction r generalizing t with
  | zero => exact g
  | succ r ih => exact ih ⟨g,c r (by omega)⟩ fun i h => c i (by omega)

theorem wordClosed (v : Valid h d a) : Scoped 0 (word h d a) := by
  apply wrapped
  apply giveScoped (by simp [Scoped])
  intro q e
  exact Nat.lt_of_lt_of_le (v q e) (by omega)

theorem wordFinal (h d : Nat) (a : Nat → Nat) : Final (word h d a) := by
  suffices ∀ t, Final t → arity t = 0 →
      Final (give d t fun q => .var (a q)) from wrapFinal (this _ .var rfl) _
  induction d with
  | zero => exact fun _ f _ => f
  | succ d ih => exact fun _ f z => ih _ (f.app .var z) rfl

theorem wordShape (h d : Nat) (a b : Nat → Nat) : Silent.Shape (word h d a) (word h d b) := by
  have aux (r : Nat) (s t : Term) (e : Silent.Shape s t) : Silent.Shape (wrap r s) (wrap r t) := by
    induction r with
    | zero => exact e
    | succ _ ih => exact ih
  apply aux (h+1)
  suffices ∀ f g, Silent.Shape f g →
      Silent.Shape (give d f fun q => .var (a q)) (give d g fun q => .var (b q)) from
    this _ _ True.intro
  induction d with
  | zero => exact fun _ _ e => e
  | succ _ ih => exact fun _ _ e => ih _ _ ⟨e,True.intro⟩

theorem wordSize (h d : Nat) (a : Nat → Nat) : size (word h d a) = h + 2*d + 2 := by
  have w (r : Nat) (t : Term) : size (wrap r t) = size t + r := by
    induction r <;> simp_all [size,wrap,Nat.add_assoc]
  have g (r : Nat) (t : Term) :
      size (give r t (fun q => .var (a q))) = size t + 2*r := by
    induction r generalizing t with
    | zero => simp [give]
    | succ r ih => rw [give,ih,size,size]; omega
  rw [word,w,g,size]
  omega

theorem entryClosed (j l : Nat) : Scoped 0 (entry j l) := by
  unfold entry
  split <;> simp [ident,dup,Scoped]

theorem offerClosed (lt : i < d) (h j l : Nat) : Scoped 0 (offer h d i j l) := by
  unfold offer
  split
  · exact wrapped (by simpa [Scoped] using lt)
  · exact entryClosed j l

theorem readClosed (lt : i < d) (h j : Nat) : Scoped 0 (readAt h d i j) := by
  refine ⟨giveScoped Nat.zero_lt_one ?_,Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  intro l _
  exact (Hide.scopedIff _).mpr (Nat.le_trans ((Hide.scopedIff _).mp (offerClosed lt h j l))
    (Nat.zero_le 1))

/-- Run the two blocks of lambdas. The chosen link determines the operator
of the final application to D. This is an ordinary strong beta path. -/
theorem query (v : Valid h d a) (lt : i < d) (j : Nat) :
    Typable n (.app (readAt h d i j) (word h d a)) → Typable n (.app (entry j (a i)) dup) := by
  intro ok
  have s := ok.step .root
  let u := offer h d i j
  have o : (fun t : Term => t.subst (single (word h d a))) ∘ u = u := by
    funext l
    exact (offerClosed lt h j l).keepSub (by simp)
  have f := giveMap (fun t => t.subst (single (word h d a))) (fun _ _ => rfl) (h+1) (.var 0) u
  rw [o] at f
  change Typable n (.app ((give (h+1) (.var 0) u).subst (single (word h d a))) dup) at s
  rw [f] at s
  have g := runBlock (h+1) (give d (.var h) (fun q => .var (a q))) u
  rw [giveMap (fun t => fill (h+1) t u) (fillApp u (h+1)),fillSlot (Nat.lt_succ_self h)
    (offerClosed lt h j h)] at g
  have first : offer h d i j h = wrap d (.var i) := by simp [offer]
  have rest : ∀ q, q < d → fill (h+1) (.var (a q)) u = entry j (a q) := by
    intro q e
    have l := v q e
    rw [fillSlot (by omega) (offerClosed lt h j _)]
    simp [offer,Nat.ne_of_lt l]
  rw [first,giveExt d _ (u := (fun t => fill (h+1) t u) ∘ (fun q => Term.var (a q)))
    (v := fun q => entry j (a q)) rest] at g
  have z := runBlock d (.var i) (fun q => entry j (a q))
  rw [fillSlot (u := fun q => entry j (a q)) lt (entryClosed j (a i))] at z
  exact (s.steps (onLeft g dup)).steps (onLeft z dup)

theorem hit (v : Valid h d a) (lt : i < d) (n : Nat) :
    ¬ Typable n (.app (readAt h d i (a i)) (word h d a)) := by
  intro ok
  have z := query v lt _ ok
  rw [entry,if_pos rfl] at z
  exact Hide.noLoop n z

end FrontierResearch.Word
