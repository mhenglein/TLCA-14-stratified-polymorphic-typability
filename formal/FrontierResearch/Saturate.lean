namespace FrontierResearch.Check

variable {A : Type}

/-- Keep the computed table and the two facts needed for induction. -/
structure Table (all : List A) (ok : A → Prop) (rule : List A → A → Prop) where
  rows : List A
  sound : ∀ x ∈ rows, ok x
  closed : ∀ x ∈ all, rule rows x → x ∈ rows

/-- At each recursive call at least one candidate leaves the pending list.
Soundness of each insertion suffices. No guessed iteration count. -/
def fill (all : List A) (ok : A → Prop) (rule : List A → A → Prop)
    [∀ l, DecidablePred (rule l)]
    (step : ∀ l, (∀ x ∈ l, ok x) → ∀ x, rule l x → ok x)
    (done todo : List A) (valid : ∀ x ∈ done, ok x)
    (cover : ∀ x ∈ all, x ∈ done ∨ x ∈ todo) : Table all ok rule :=
  if h : ∃ x ∈ todo, rule done x then
    let next := todo.filter fun x => decide (rule done x)
    let rest := todo.filter fun x => !decide (rule done x)
    have shrink : rest.length < todo.length := by
      obtain ⟨x,m,r⟩ := h
      exact List.length_filter_lt_length_iff_exists.mpr ⟨x,m,by simp [r]⟩
    fill all ok rule step (next ++ done) rest
      (by
        intro x m
        rcases List.mem_append.mp m with a | b
        · exact step done valid x (of_decide_eq_true (List.mem_filter.mp a).2)
        · exact valid x b)
      (by
        intro x m
        rcases cover x m with a | b
        · exact .inl (List.mem_append_right _ a)
        · by_cases r : rule done x
          · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨b,by simp [r]⟩))
          · exact .inr (List.mem_filter.mpr ⟨b,by simp [r]⟩))
  else
    ⟨done,valid,fun x m r => (cover x m).resolve_right (fun e => h ⟨x,e,r⟩)⟩
termination_by todo.length

def saturate (all : List A) (ok : A → Prop) (rule : List A → A → Prop)
    [∀ l, DecidablePred (rule l)]
    (step : ∀ l, (∀ x ∈ l, ok x) → ∀ x, rule l x → ok x) : Table all ok rule :=
  fill all ok rule step [] all (by simp) (fun _ h => .inr h)

end FrontierResearch.Check
