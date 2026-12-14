import Q474.Geometry.UnitCharacter
import Q474.Geometry.AffineRestriction
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! The unit coordinates of a closed stratum in the affine split torus.
Properness supplies a nonzero relation over the original field. -/

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α] {W : Scheme.{0}}

noncomputable def torusMonomial (K : Type) [Field K] (u : α → ℤ) :
    (AddMonoidAlgebra K (α → ℤ))ˣ where
  val := single u 1
  inv := single (-u) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, one_mul, ← one_def]
  inv_val := by rw [single_mul_single, neg_add_cancel, one_mul, ← one_def]

noncomputable def stratumUnits (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) (j : α) :
    W.Rawˣ := Units.map i.spCoord.toMonoidHom (torusMonomial K (Pi.basisFun ℤ α j))

theorem stratumUnits_regular (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) (j : α) (w : W) :
    W.RegAt w (stratumUnits i j).val :=
  i.regAt_spCoord _ _

theorem stratumUnits_eval (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) (j : α)
    {L : Type} [Field L] (z : W.pt L) :
    z.eval (stratumUnits i j).val = (i.pt z).toRingHom (single (Pi.basisFun ℤ α j) 1) :=
  i.eval_spCoord _ _

theorem torus_monomial_eval {L : Type} [Field L]
    (g : AddMonoidAlgebra K (α → ℤ) →+* L) (u : α → ℤ) :
    g (single u 1) = ∏ j, g (single (Pi.basisFun ℤ α j) 1) ^ u j := by
  classical
  let f : (α → ℤ) →ₗ[ℤ] Additive Lˣ := AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (Units.map g.toMonoidHom (torusMonomial K a))
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        change g (single 0 1) = 1
        rw [← one_def, map_one]
      map_add' := fun a b => by
        apply Additive.toMul.injective
        apply Units.ext
        change g (single (a + b) 1) = g (single a 1) * g (single b 1)
        rw [← map_mul, single_mul_single, one_mul] }
  let z := fun j => (f (Pi.basisFun ℤ α j)).toMul
  have he : f = pointOnWeights z := by
    apply (Pi.basisFun ℤ α).ext
    intro j
    have hj : Pi.basisFun ℤ α j = fun i => if i = j then 1 else 0 := by
      funext i
      by_cases h : i = j
      · subst i
        simp
      · simp [h]
    exact ((congrArg (pointOnWeights z) hj).trans (pointOnWeights_coordinate z j)).symm
  change ((f u).toMul : L) = torusCharacter z u
  rw [he, pointOnWeights_value]

private theorem closed_stratum_kernel {R : Type} [CommRing R] [IsIntegral W]
    (i : W ⟶ Sp R) [IsClosedImmersion i] (hp : Set.range i ≠ Set.univ) :
    ∃ r : R, r ≠ 0 ∧ i.spFn r = 0 := by
  have := (IsClosedImmersion.isAffine_surjective_of_isAffine i).1
  by_contra! he
  have hi : Function.Injective i.spFn := by
    intro a b h
    apply sub_eq_zero.mp
    by_contra hne
    exact he (a - b) hne (by rw [map_sub, h, sub_self])
  have hdom : IsDominant i := by
    apply isDominant_of_of_appTop_injective
    intro s t h
    obtain ⟨a, rfl⟩ := Sp.global.surjective s
    obtain ⟨b, rfl⟩ := Sp.global.surjective t
    apply congrArg Sp.global
    apply hi
    have hval (r : R) : i.spFn r =
        W.germOs ⊤ (genericPoint W) trivial (i.appTop (Sp.global r)) := by
      rw [Scheme.Hom.spFn_apply, W.atGen_apply]
      erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
        Scheme.Hom.mapOs_germOs]
      rfl
    rw [hval, hval, h]
  exact hp (i.isClosedEmbedding.isClosed_range.closure_eq.symm.trans i.denseRange.closure_range)

theorem stratum_relation [IsIntegral W] (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    [IsClosedImmersion i] (hp : Set.range i ≠ Set.univ) :
    let ρ := i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))
    letI := ρ.spFn.toAlgebra
    genericEquations K (fun j => W.atGen (stratumUnits i j).val) ≠ ⊥ := by
  intro ρ
  let _ := ρ.spFn.toAlgebra
  obtain ⟨p, hp, he⟩ := closed_stratum_kernel i hp
  have hcoeff (c : K) : algebraMap K W.Fn c = i.spFn (single 0 c) :=
    i.spFn_comp_map singleZeroRingHom c
  have hrel : p.coeff ∈ genericEquations K (fun j => W.atGen (stratumUnits i j).val) := by
    have he' : i.spFn (p.coeff.sum single) = 0 := by rw [sum_coeff_single, he]
    rw [genericEquations, LinearMap.mem_ker, Finsupp.linearCombination_apply, ← he']
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    dsimp only
    rw [Algebra.smul_def, hcoeff]
    change i.spFn (single 0 (p.coeff u)) *
      (∏ j, i.spFn (single (Pi.basisFun ℤ α j) 1) ^ u j) = _
    rw [← torus_monomial_eval, ← map_mul, single_mul_single, zero_add, mul_one]
  intro h
  rw [h, Submodule.mem_bot] at hrel
  exact hp (coeff_eq_zero.mp hrel)

end Q474.Geometry
