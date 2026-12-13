import JoinRow

namespace Q404

theorem close_cycle {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (S : Set ι)
    (h : ∀ x ∈ S, π x ∈ S) {x y : ι} (hx : x ∈ S) (hy : π.SameCycle x y) : y ∈ S := by
  obtain ⟨n, _, rfl⟩ := hy.exists_pow_eq'
  suffices ∀ m : ℕ, (π ^ m) x ∈ S from this n
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h _ ih

theorem close {N : ℕ} [NeZero N] (f : Fin N → Fin N)
    (h : ∀ S : Set (Fin N), S.Nonempty → (∀ x ∈ S, f x ∈ S) → ∀ x, x ∈ S)
    (hl : ∀ i, i.val+1=N → (f i).val=0)
    (hp : ∀ i, i.val+1 ≠ N → Nat.Prime (i.val + (f i).val + 2)) :
    ∃ σ : Equiv.Perm (Fin N), Guy.Row σ ∧ ∀ i j, i.val+1=j.val → f (σ i)=σ j := by
  have hf : Function.Surjective f :=
    h (Set.range f) ⟨f 0, 0, rfl⟩ (fun x _ => ⟨x, rfl⟩)
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)
  apply Guy.row_of_transitive π _ hl hp
  intro x
  apply h {y | π.SameCycle x y} ⟨x, Equiv.Perm.SameCycle.refl _ _⟩
  intro y hy
  change π.SameCycle x y at hy
  change π.SameCycle x (π y)
  exact hy.apply_right

end Q404

