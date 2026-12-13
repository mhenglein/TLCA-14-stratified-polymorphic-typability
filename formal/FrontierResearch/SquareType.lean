import FrontierResearch.SquareRun

namespace FrontierResearch.Square
open Term Ty Descent

def receiver (a r : Ty) := Ty.arr (.arr bottom r) (.arr a r)
def output (a r : Ty) := Ty.arr (receiver a r) r
def instanceAt (v x : Ty) := Ty.arr (.arr x v) v

theorem outputClosed (a' : Closed a) (r' : Closed r) : Closed (output a r) :=
  ⟨⟨⟨Nat.zero_lt_one,r'⟩,a',r'⟩,r'⟩

theorem add (d : Clean (.scope 0) Γ) (c : Closed a) : Clean (.scope 0) (a :: Γ) := by
  simp [Clean,c]
  exact d

/-- B and F retain the original assumptions, also when they share variables.
The ignored binder of λa.F accepts a function from bottom to the result. -/
theorem flexible (pos : 1 ≤ n) (c : Clean (.scope 0) Γ)
    (df : Deriv n Γ f (.arr a r)) (db : Deriv n Γ b a) (cx : Closed x) :
    Deriv n Γ (value f b) (instanceAt (output a r) x) := by
  have co := outputClosed (db.closed c) (df.closed c).2
  have cp : Closed (.arr x (output a r)) := ⟨cx,co⟩
  have cz : Closed bottom := Nat.zero_lt_one
  have cd : Closed (.arr bottom r) := ⟨cz,co.2⟩
  have c₁ := add c cp
  have c₂ := add c₁ co.1
  have c₃ := add c₂ cz
  have q : Deriv n _ f.shift.shift.shift.discard (receiver a r) :=
    .lam cd ((((df.shift c).shift c₁).shift c₂).shift c₃)
  have z := fromLeaf (show Deriv n _ (.var 0) bottom from
    Deriv.var (Γ := bottom :: receiver a r :: .arr x (output a r) :: Γ) rfl) pos cx
  have p := Deriv.app (Deriv.var (a := .arr x (output a r)) (i := 2) rfl) z
  have arg := Deriv.lam cz (Deriv.app p q)
  have u := Deriv.app (Deriv.var (a := receiver a r) (i := 0) rfl) arg
  exact .lam cp (.lam co.1 (.app u ((db.shift c).shift c₁)))

/-- Opening a shared scheme changes precisely the domain at depth two. -/
theorem use (pos : 3 ≤ n) (c : Closed v) (a : Closed x)
    (s : Deriv n Γ t (.all (instanceAt v (.ref 0)))) :
    Deriv n Γ t (instanceAt v x) := by
  obtain ⟨e,h⟩ := unchanged c (u := x)
  have cost : (instanceAt v (.ref 0)).level 0 ≤ n := by
    rw [instanceAt,level,level,h]
    exact pos
  simpa only [instanceAt,openAt,e,if_true] using Deriv.inst s cost a

theorem separate (pos : 1 ≤ n) :
    Typable n (.app (value f b) (value f b)) ↔ Typable n (.app f b) := by
  refine ⟨recover pos,?_⟩
  rintro ⟨Γ,_,c,h⟩
  obtain ⟨a,r,df,db⟩ := appParts h
  have y : Closed (.atom 0) := True.intro
  have o := outputClosed (db.closed c) (df.closed c).2
  exact ⟨_,_,c,.app (flexible pos c df db (x := .arr (.atom 0) (output a r)) ⟨y,o⟩)
    (flexible pos c df db y)⟩

theorem shared :
    Typable n (.app dup (value f b)) ↔ 3 ≤ n ∧ Typable n (.app f b) := by
  constructor
  · intro h
    have call : Follow 0 1 (body f b) := .body (.fn (.arg (.body (.fn .call))))
    have p : 3 ≤ n := barrier .here call h
    exact ⟨p,recover (by omega) (h.step .root)⟩
  rintro ⟨pos,Γ,_,c,h⟩
  obtain ⟨a,r,df,db⟩ := appParts h
  have o := outputClosed (db.closed c) (df.closed c).2
  obtain ⟨i,fresh⟩ := pickFresh (output a r :: Γ)
  have fi : Clean (.fresh i) Γ := fun _ e => fresh _ (List.mem_cons_of_mem _ e)
  have y : Closed (.atom i) := True.intro
  have gen := Deriv.gen fi (flexible (by omega) c df db y)
  simp only [instanceAt,close,if_true,noClose (fresh _ List.mem_cons_self)] at gen
  let s := Ty.all (instanceAt (output a r) (.ref 0))
  have v : Deriv n (s :: Γ) (.var 0) s := .var rfl
  have g := use pos o (x := .arr (.atom i) (output a r)) ⟨y,o⟩ v
  exact ⟨_,_,c,.app (.lam (gen.closed c) (.app g (use pos o y v))) gen⟩

end FrontierResearch.Square
