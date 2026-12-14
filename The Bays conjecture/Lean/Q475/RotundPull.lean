import Q475.RotundBase

noncomputable section
namespace Q475
variable {n m : ℕ} (V : Set (Point n)) (f : V → ℂ)

theorem addForm_mem_coord (u : Fin n → ℤ) :
    (fun p : V => addForm u p.val.1) ∈ coord V := by
  have he : (fun p : V => addForm u p.val.1) =
      ∑ i, algebraMap ℂ (V → ℂ) (u i : ℂ) * (fun p : V => p.val.1 i) := by
    funext p
    simp only [Finset.sum_apply, Pi.mul_apply]
    rfl
  rw [he]
  apply Subalgebra.sum_mem
  intro i _
  apply mul_mem ((coord V).algebraMap_mem _)
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))

theorem character_mem_coord (u : Fin n → ℤ) :
    (fun p : V => character u p.val.2) ∈ coord V :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

theorem rowCoord_le_coord (A : Fin m → Fin n → ℤ) : rowCoord V A ≤ coord V := by
  apply Algebra.adjoin_le
  rintro _ (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
  · exact addForm_mem_coord V u
  · exact character_mem_coord V u

theorem rab_pull_ne_zero (hi : Irred V) (hf : f ∈ coord V) (hn : f ≠ 0)
    (g : V → ℂ) (hg : g ∈ coord V) (h : g ≠ 0) : g ∘ rabProj V f ≠ 0 := by
  intro hz
  apply hi.2 f g hf hg hn h
  funext p
  change f p * g p = 0
  by_cases hp : f p = 0
  · exact mul_eq_zero.mpr (.inl hp)
  let q : Point (n+1) := (Fin.cons 1 p.val.1, Fin.cons (f p) p.val.2)
  have hq : q ∈ rab V f := by
    refine ⟨p.property, hp, ?_⟩
    change f p = 1 * f p
    exact (one_mul _).symm
  have hg0 : g p = 0 := congrFun hz (⟨q,hq⟩ : rab V f)
  exact mul_eq_zero.mpr (.inr hg0)

def rabPull : (V → ℂ) →ₐ[ℂ] (rab V f → ℂ) where
  toFun g := g ∘ rabProj V f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

theorem rab_pull_independent (hi : Irred V) (hf : f ∈ coord V) (hn : f ≠ 0)
    (g : Fin m → V → ℂ) (hg : ∀ i, g i ∈ coord V) (ha : AlgebraicIndependent ℂ g) :
    AlgebraicIndependent ℂ (fun i => g i ∘ rabProj V f) := by
  have hle : Algebra.adjoin ℂ (Set.range g) ≤ coord V := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hg i
  apply ha.map (f := rabPull V f)
  intro x hx y hy he
  by_contra h
  exact rab_pull_ne_zero V f hi hf hn (x-y) ((coord V).sub_mem (hle hx) (hle hy))
    (sub_ne_zero.mpr h) (show rabPull V f (x-y) = 0 by rw [map_sub, he, sub_self])

theorem rab_pull_row {l : ℕ} (A : Fin m → Fin (n+1) → ℤ) (B : Fin l → Fin n → ℤ)
    (h : ∀ u ∈ Submodule.span ℤ (Set.range B), (Fin.cons 0 u : Fin (n+1) → ℤ) ∈
      Submodule.span ℤ (Set.range A))
    (g : V → ℂ) (hg : g ∈ rowCoord V B) :
    g ∘ rabProj V f ∈ rowCoord (rab V f) A := by
  suffices rowCoord V B ≤ (rowCoord (rab V f) A).comap (rabPull V f) from this hg
  apply Algebra.adjoin_le
  rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · change (fun w : rab V f => addForm u (rabProj V f w).val.1) ∈ rowCoord (rab V f) A
    apply Algebra.subset_adjoin
    refine Or.inl ⟨_, h u hu, ?_⟩
    funext w
    simp [addForm, Fin.sum_univ_succ, rabProj, tailPoint]
  · change (fun w : rab V f => character u (rabProj V f w).val.2) ∈ rowCoord (rab V f) A
    apply Algebra.subset_adjoin
    refine Or.inr ⟨_, h u hu, ?_⟩
    funext w
    simp [character, Fin.prod_univ_succ, rabProj, tailPoint]

end Q475
