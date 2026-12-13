import FrontierResearch.ColumnControls

namespace FrontierResearch.Column
open Term

/-- There are h eligible columns. All selectors have the same arity. -/
def width (n h : Nat) := h + (n-1)

def pick (n : Nat) (i : Fin h) := wrap i.val (first (width n h - (i.val+1)))

structure Rows (n h : Nat) where
  u : List Bool
  v : List Bool
  left : u.length = width n h
  right : v.length = width n h

def Rows.fn (r : Rows n h) := twice (width n h) r.u r.v
def Rows.run (r : Rows n h) (i : Fin h) := Term.app r.fn (pick n i)
def Rows.agree (r : Rows n h) (i : Fin h) := r.u[i.val]? = r.v[i.val]?

theorem Rows.closed (r : Rows n h) (i : Fin h) : Scoped 0 (r.run i) :=
  Column.closed _ _ _ _ _

theorem Rows.split (r : Rows n h) (i : Fin h) :
    ∃ l w l' w' : List Bool, ∃ a b : Bool,
      l.length = i.val ∧ w.length = width n h - (i.val+1) ∧
      l.length = l'.length ∧ w.length = w'.length ∧
      (r.agree i ↔ a = b) ∧
      r.run i = test (width n h) l.length w.length (l ++ a :: w) (l' ++ b :: w') := by
  have lu : i.val < r.u.length := by rw [r.left,width]; omega
  have lv : i.val < r.v.length := by rw [r.right,width]; omega
  have part : ∀ (u : List Bool) (p : i.val < u.length),
      u.take i.val ++ u[i.val] :: u.drop (i.val+1) = u := by
    intro u p
    rw [← List.drop_eq_getElem_cons p,List.take_append_drop]
  refine ⟨r.u.take i.val, r.u.drop (i.val+1), r.v.take i.val, r.v.drop (i.val+1),
    r.u[i.val],r.v[i.val],?_,?_,?_,?_,?_,?_⟩
  · simp [Nat.le_of_lt lu]
  · simp [r.left]
  · simp [r.left,r.right]
  · simp [r.left,r.right]
  · simp [agree,List.getElem?_eq_getElem lu,List.getElem?_eq_getElem lv]
  · rw [part _ lu,part _ lv,List.length_take,Nat.min_eq_left (by omega),List.length_drop,r.left]
    rfl

theorem Rows.lookup (pos : 2 ≤ n) (r : Rows n h) (i : Fin h) :
    Typable n (r.run i) ↔ r.agree i := by
  obtain ⟨l,w,s,t,a,b,_,len,p,q,eq,e⟩ := r.split i
  have hi : w.length ≤ width n h := by omega
  have lo : ¬ w.length + 2 ≤ n := by unfold width at len; omega
  rw [e,eq,exactOrder pos l w s t p q hi,or_iff_left lo]

theorem Rows.goodStep (r : Rows n h) (i : Fin h) (s : Beta (r.run i) p t) : Typable 0 t := by
  obtain ⟨l,w,u,v,a,b,_,_,x,y,_,e⟩ := r.split i
  rw [e] at s
  exact after _ l w u v x y a b s

/-- A closed function that answers every lookup of one bit string.
True means rejection here, so a singleton gives a diagonal failure. -/
def storeBits (n : Nat) (b : Fin h → Bool) : Rows n h :=
  ⟨List.replicate (width n h) false,List.ofFn b ++ List.replicate (n-1) false,
   by simp,by simp [width]⟩

theorem getBit (n : Nat) (b : Fin h → Bool) (i : Fin h) :
    (storeBits n b).agree i ↔ b i = false := by
  have lu : i.val < width n h := by unfold width; omega
  have lv : i.val < (List.ofFn b).length := by simp
  simp only [Rows.agree,storeBits,List.getElem?_append_left lv,List.getElem?_replicate,if_pos lu,
    List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq]
  exact eq_comm

theorem indexed (pos : 2 ≤ n) (b : Fin h → Bool) (i : Fin h) :
    Typable n ((storeBits n b).run i) ↔ b i = false :=
  ((storeBits n b).lookup pos i).trans (getBit _ _ _)

end FrontierResearch.Column
