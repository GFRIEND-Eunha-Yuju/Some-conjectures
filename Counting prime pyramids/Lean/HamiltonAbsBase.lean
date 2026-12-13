import HamiltonBase

namespace Q404
variable {α : Type} [DecidableEq α]
def Chain (E : α → α → Prop) (x y : α) (S : Finset α) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.toFinset = S ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain E
def Gadget (E : α → α → Prop) (x y t : α) (S : Finset α) : Prop :=
  Chain E x t S ∧ ∀ a b T, Chain E a b T → E x a → E b y → Disjoint S T → Chain E x t (S ∪ T)
variable {E : α → α → Prop} {x y a b : α} {S T : Finset α}
theorem Chain.left (h : Chain E x y S) : x ∈ S := by
  obtain ⟨l,_,rfl,hx,_⟩ := h
  cases l <;> simp_all
theorem Chain.right (h : Chain E x y S) : y ∈ S := by
  obtain ⟨l,_,rfl,_,hy,_⟩ := h
  rw [List.mem_toFinset]
  exact List.mem_of_getLast? hy
theorem Chain.append (h : Chain E x y S) (g : Chain E a b T) (hd : Disjoint S T)
    (he : E y a) : Chain E x b (S ∪ T) := by
  obtain ⟨l,hl,rfl,hx,hy,cl⟩ := h
  obtain ⟨r,hr,rfl,ha,hb,cr⟩ := g
  refine ⟨l ++ r,List.nodup_append.mpr ⟨hl,hr,?_⟩,by simp,?_,?_,cl.append cr ?_⟩
  · intro i hi j hj hij
    subst j
    exact Finset.disjoint_left.mp hd (by simpa using hi : i ∈ l.toFinset) (by simpa using hj)
  · simp [List.head?_append,hx]
  · simp [List.getLast?_append,hb]
  · simp [hy,ha,he]
end Q404

