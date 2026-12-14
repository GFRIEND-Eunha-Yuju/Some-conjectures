module

public import Mathlib
public import Q472Short.Power
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import Mordell.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Finite torsion from the closed fibre of multiplication

Adapted from AxiomMath/Stacks, GroupScheme/AbelianVariety/TorsionPoints.lean,
012108f61d7f92a6ffc35ec3f263b6da5d438125 and AxiomMath/Mordell,
MordellWeil/TorsionLifting.lean, 5678849972bbad0fb58362c61b553f413a33c86a.
Both are licensed under Apache-2.0. The proof uses a finite set-theoretic fibre
and avoids torsion subgroup schemes, keeping the field-extension statement.
-/

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace Q472Short

/-- Over an algebraically closed field, a torsion section is determined by a
point in the finite fibre of the power map over the identity. -/
theorem finite_pow_sections {k : Type u} [Field k] [IsAlgClosed k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety k A]
    (n : ℕ) (hn : IsUnit (n : k)) :
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ A | p ^ n = 1}.Finite := by
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  have : Unramified ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left :=
    unramified_zpow_of_isAlgClosed_of_isUnit k A n (by simpa using hn)
  have : IsProper (((𝟙 A : A ⟶ A) ^ (n : ℤ)).left ≫ A.hom) := by
    rw [Over.w]
    infer_instance
  have : IsProper ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left :=
    IsProper.of_comp _ A.hom
  set pk : Spec (.of k) := IsLocalRing.closedPoint k
  set e := ((η[A]).left : Spec (.of k) ⟶ A.left) pk
  have := (Scheme.Hom.finite_preimage_singleton ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left e).to_subtype
  refine Set.finite_coe_iff.1 ?_
  refine Finite.of_injective (β := ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left ⁻¹' {e})
    (fun p => ⟨(p.1.left : Spec (.of k) ⟶ A.left) pk, ?_⟩) ?_
  · have h : p.1 ≫ (𝟙 A : A ⟶ A) ^ (n : ℤ) = η[A] := by
      rw [GrpObj.comp_zpow, Category.comp_id, zpow_natCast, MonObj.one_eq_one A]
      exact p.2
    exact congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ A =>
      (f.left : Spec (.of k) ⟶ A.left) pk) h
  · intro p q hpq
    exact Subtype.ext (Over.OverMorphism.ext
      (ext_of_apply_closedPoint_eq A.hom (Over.w p.1) (Over.w q.1) (congrArg Subtype.val hpq)))

/-- `Spec` of a field extension is an epimorphism of schemes. -/
lemma epi_spec_map_algebraMap (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
  Flat.epi_of_flat_of_surjective _

section Torsion

variable {k L K : Type u} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
  [Algebra L K] [IsScalarTower k L K] (A : Over (Spec (CommRingCat.of k))) [GrpObj A]

/-- For a tower `k ⊆ L ⊆ K`, the group hom `A(L) → A_K(K)` sending a point to the section
`(Q', 1)` of the base change along `Spec K ⟶ Spec k` (`Faltings.GroupScheme.toBaseChange`), where
`Q'` is its composite with `Spec K ⟶ Spec L`. -/
noncomputable def pointsToBaseChange :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ A) →*
      (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj A) :=
  (Faltings.GroupScheme.toBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) A).comp
    { toFun := fun Q => Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))))
        (Spec.map (CommRingCat.ofHom (algebraMap L K))) (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) ≫ Q
      map_one' := MonObj.comp_one _
      map_mul' _ _ := MonObj.comp_mul _ _ _ }

/-- The `A`-component of `pointsToBaseChange A Q` is `Q` restricted along `Spec K ⟶ Spec L`. -/
lemma pointsToBaseChange_left_fst
    (Q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ A) :
    (pointsToBaseChange (K := K) A Q).left ≫
        pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      Spec.map (CommRingCat.ofHom (algebraMap L K)) ≫ Q.left :=
  Faltings.GroupScheme.toBaseChange_left_fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) A _

/-- The map `A(L) → A_K(K)` is injective, `Spec K ⟶ Spec L` being an epimorphism. -/
lemma pointsToBaseChange_injective :
    Function.Injective (pointsToBaseChange (L := L) (K := K) A) := by
  intro Q₁ Q₂ h
  have := epi_spec_map_algebraMap L K
  have h' := congrArg (fun R => R.left ≫
    pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))) h
  simp only [pointsToBaseChange_left_fst] at h'
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

end Torsion

/-- For an abelian variety `A` over a number field `k`, a field `L ⊇ k` and `m ≥ 1`, the group
`A(L)` has finitely many `m`-torsion points: `A(L)[m]` injects into `A_{L̄}(L̄)[m]`, which is
finite. -/
theorem finite_setOf_pow_eq_one {k L : Type u} [Field k] [NumberField k] [Field L]
    [Algebra k L] (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {m : ℕ} (hm : 1 ≤ m) :
    {Q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ A | Q ^ m = 1}.Finite := by
  have : IsIntegral A.left := GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
    (𝟙 _) (𝟙 _) A.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  have : IsAbelianVariety k A := .mk (toIsProperVariety := .mk (toIsVariety := .mk))
  let K := AlgebraicClosure L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have hunit : IsUnit (m : K) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
  have hfin := finite_pow_sections
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj A) m hunit
  let F : {Q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ A | Q ^ m = 1} →
      {P : 𝟙_ (Over (Spec (.of K))) ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj A | P ^ m = 1} :=
    fun Q => ⟨pointsToBaseChange (L := L) (K := K) A Q.1, by
      change (pointsToBaseChange (L := L) (K := K) A Q.1) ^ m = 1
      rw [← map_pow, show Q.1 ^ m = 1 from Q.2, map_one]⟩
  have := hfin.to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective F fun a b h => Subtype.ext ?_)
  exact pointsToBaseChange_injective (K := K) A (congrArg Subtype.val h)

end Q472Short
end

#print axioms Q472Short.finite_setOf_pow_eq_one
