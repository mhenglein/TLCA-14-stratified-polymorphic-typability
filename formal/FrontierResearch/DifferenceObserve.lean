import FrontierResearch.DifferenceEdge

namespace FrontierResearch.Difference
open Term Ty Uniform Descent Word

/-- Ranks remain attached to the two slots, independently of which
of the three terms takes a step. -/
def Related (n i j x y : Nat) (t u v : Term) :=
  ∃ Γ a b r, Clean (.scope 0) Γ ∧ Deriv n Γ t r ∧
    Γ[i]? = some a ∧ Γ[j]? = some b ∧
    Has n u a ∧ Has n v b ∧ left a = x ∧ left b = y

theorem Related.swap (d : Related n i j x y t u v) : Related n j i y x t v u := by
  obtain ⟨_,_,_,_,c,f,h,e,l,r,g,w⟩ := d
  exact ⟨_,_,_,_,c,f,e,h,r,l,w,g⟩

theorem Related.input (d : Related n i j x y t u v) (s : Steps k u w) :
    Related n i j x y t w v := by
  induction s with
  | nil => exact d
  | cons z _ ih =>
    obtain ⟨_,_,_,_,c,f,h,e,l,r,g,w⟩ := d
    obtain ⟨_,q⟩ := normalize f c
    exact ih ⟨_,_,_,_,pruneClean c,q.forget,by simp [pruneEnv,h],by simp [pruneEnv,e],
      l.step z,r.pruned,by rw [pruneLeft,g],by rw [pruneLeft,w]⟩

theorem Related.body (d : Related n i j x y t u v) (s : Steps k t w) :
    Related n i j x y w u v := by
  induction s with
  | nil => exact d
  | cons z _ ih =>
    obtain ⟨_,_,_,_,c,f,h,e,l,r,g,w⟩ := d
    obtain ⟨_,q⟩ := normalize f c
    exact ih ⟨_,_,_,_,pruneClean c,q.contract (pruneClean c) z,by simp [pruneEnv,h],
      by simp [pruneEnv,e],l.pruned,r.pruned,by rw [pruneLeft,g],by rw [pruneLeft,w]⟩

def Long (n : Nat) (t : Term) := ∃ k d, n ≤ k+1 ∧ Steps d t (first k)
def Call (i j : Nat) (t : Term) := ∃ v k, Steps k t v ∧ Edge i j v

theorem Related.force (d : Related n i j x y t u v) (a : Long n u) (b : Long n v)
    (p : Call i j t) : x = y + 1 := by
  obtain ⟨_,_,l,s⟩ := a
  obtain ⟨_,_,r,w⟩ := b
  obtain ⟨_,_,f,e⟩ := p
  obtain ⟨_,_,_,_,c,g,z,h,u,v,rfl,rfl⟩ := (((d.input s).swap.input w).swap.body f)
  exact unit e g c z h (u.rigid l) (v.rigid r)

/-- All observations of a saturated block use one height function.
The witnesses for two edges need not be the same reduction. -/
def Consistent (n m : Nat) (u : Nat → Term) (t : Term) (h : Nat → Nat) :=
  ∀ i j, i < m → j < m → Long n (u i) → Long n (u j) → Call i j t → h i = h j + 1

def heights (vs : List Ty) (i : Nat) := left (vs[i]?.getD bottom)

theorem simultaneous (row : Row n m a vs) (c : Clean (.scope 0) Γ)
    (d : Reduced n Γ (wrap m t) a p)
    (e : ∀ i, i < m → ∃ b, vs[i]? = some b ∧ Has n (u i) b) :
    Consistent n m u t (heights vs) := by
  obtain ⟨_,_,w⟩ := row.under c d
  have clean : Clean (.scope 0) (vs ++ Γ) := by
    intro b hb
    rcases List.mem_append.mp hb with hv | k
    · obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨_,f,_,g,q⟩ := e i (by rw [← row.length]; exact (List.getElem?_eq_some_iff.mp k).choose)
      rw [f] at k
      cases k
      exact q.closed g
    exact c _ k
  intro i j hi hj x y call
  obtain ⟨b,p,l⟩ := e i hi
  obtain ⟨r,q,g⟩ := e j hj
  have rel : Related n i j (heights vs i) (heights vs j) t (u i) (u j) :=
    ⟨_,b,r,_,clean,w.forget,by rw [List.getElem?_append_left (by rwa [row.length]),p],
      by rw [List.getElem?_append_left (by rwa [row.length]),q],l,g,
      by simp [heights,p],by simp [heights,q]⟩
  exact rel.force x y call

theorem observed (s : Steps k f g) (b : Inside (give m (wrap m t) u) g)
    (d : Typable n f) : ∃ h, Consistent n m u t h := by
  obtain ⟨_,_,c,w⟩ := (d.steps s).inside b
  obtain ⟨_,q⟩ := normalize w c
  obtain ⟨_,_,_,v,r,e⟩ := extract q
  exact ⟨_,simultaneous r (pruneClean c) v fun i h => by
    obtain ⟨_,p,l⟩ := e i h
    exact ⟨_,p,_,pruneClean c,l⟩⟩

end FrontierResearch.Difference
