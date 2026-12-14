import Q474.Geometry.TorusStratum

/-! Universal property of the actual affine torus in terms of regular
units. This includes equality of the pulled-back monomials on every stalk. -/

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α] {W : Scheme.{0}}

private theorem basis_weight (i : α) [DecidableEq α] :
    Pi.basisFun ℤ α i = fun j => if j = i then 1 else 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

private noncomputable def sections_linear (f : α → W.Rawˣ) :
    (α → ℤ) →ₗ[ℤ] Additive W.Rawˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun u => Additive.ofMul (sectionCharacter f u)
      map_zero' := by simp [sectionCharacter]
      map_add' := by
        intro u v
        simp only [sectionCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib,
          ofMul_mul] }

theorem sectionCharacter_basis (f : α → W.Rawˣ) (i : α) :
    sectionCharacter f (Pi.basisFun ℤ α i) = f i := by
  classical
  rw [basis_weight, sectionCharacter, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem stratumUnits_monomial (q : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (u : α → ℤ) :
    q.spCoord (single u 1) = (sectionCharacter (stratumUnits q) u).val := by
  let l : (α → ℤ) →ₗ[ℤ] Additive W.Rawˣ := AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (Units.map q.spCoord.toMonoidHom (torusMonomial K a))
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        change q.spCoord (single 0 1) = 1
        rw [← one_def, map_one]
      map_add' := fun a b => by
        apply Additive.toMul.injective
        apply Units.ext
        change q.spCoord (single (a + b) 1) =
          q.spCoord (single a 1) * q.spCoord (single b 1)
        rw [← map_mul, single_mul_single, one_mul] }
  have he : l = sections_linear (stratumUnits q) := by
    apply (Pi.basisFun ℤ α).ext
    intro j
    apply Additive.toMul.injective
    exact (sectionCharacter_basis (stratumUnits q) j).symm
  change (l u).toMul.val = _
  rw [he]
  rfl

theorem stratumUnits_polynomial (q : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (p : AddMonoidAlgebra K (α → ℤ)) :
    q.spCoord p = ∑ a ∈ p.coeff.support,
      (q ≫ Sp.map singleZeroRingHom).spCoord (p.coeff a) *
        (sectionCharacter (stratumUnits q) a).val := by
  calc
    _ = q.spCoord (p.coeff.sum single) := by rw [sum_coeff_single]
    _ = _ := by
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Scheme.Hom.spCoord_comp_map, ← stratumUnits_monomial]
      change _ = q.spCoord (single 0 (p.coeff a)) * q.spCoord (single a 1)
      rw [← map_mul, single_mul_single, zero_add, mul_one]

theorem torus_hom_ext (q q' : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (h : q ≫ Sp.map singleZeroRingHom = q' ≫ Sp.map singleZeroRingHom)
    (he : ∀ i, (stratumUnits q i).val = (stratumUnits q' i).val) :
    q = q' := by
  have he' : stratumUnits q = stratumUnits q' := funext fun i => Units.ext (he i)
  apply Scheme.Hom.ext_spCoord
  intro p
  rw [stratumUnits_polynomial q, stratumUnits_polynomial q', h, he']

theorem torus_lift (ρ : W ⟶ Sp K) (f : α → W.Rawˣ)
    (hf : ∀ i x, W.RegAt x (f i).val) :
    ∃ q : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)),
      q ≫ Sp.map singleZeroRingHom = ρ ∧ ∀ i, (stratumUnits q i).val = (f i).val := by
  let χ : Multiplicative (α → ℤ) →* W.Raw :=
    { toFun := fun a => (sectionCharacter f a.toAdd).val
      map_one' := by
        change (sectionCharacter f 0).val = 1
        simp [sectionCharacter]
      map_mul' := fun a b => by
        change (sectionCharacter f (a.toAdd + b.toAdd)).val = _
        simp only [sectionCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib,
          Units.val_mul] }
  let r : AddMonoidAlgebra K (α → ℤ) →+* W.Raw :=
    liftNCRingHom ρ.spCoord χ (fun _ _ => mul_comm _ _)
  have hr (a : α → ℤ) (c : K) :
      r (single a c) = ρ.spCoord c * (sectionCharacter f a).val := by
    unfold r
    erw [liftNCRingHom_single]
    rfl
  have hr' (p) : W.RegOn Set.univ (r p) := by
    intro x _
    change r p ∈ W.regAtSubring x
    rw [← sum_coeff_single p, Finsupp.sum, map_sum]
    apply sum_mem
    intro a _
    rw [hr]
    exact mul_mem (show _ ∈ W.regAtSubring x from ρ.regAt_spCoord _ x)
      (show _ ∈ W.regAtSubring x from sectionCharacter_reg f hf a x)
  obtain ⟨q, hq⟩ := Scheme.Hom.exists_spCoord r hr'
  refine ⟨q, ?_, ?_⟩
  · apply Scheme.Hom.ext_spCoord
    intro a
    rw [Scheme.Hom.spCoord_comp_map, hq]
    change r (single 0 a) = _
    simp [hr, sectionCharacter]
  · intro i
    change q.spCoord (single (Pi.basisFun ℤ α i) 1) = _
    rw [hq, hr, sectionCharacter_basis, map_one, one_mul]

end Q474.Geometry
