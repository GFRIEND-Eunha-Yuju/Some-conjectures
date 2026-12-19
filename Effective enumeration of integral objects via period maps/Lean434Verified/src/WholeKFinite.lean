import FieldJointChart
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Closed charts over a field and descent of positive dimension

Over a field, a locally finite type scheme of dimension at most zero is locally
quasi-finite over the base. This property survives arbitrary field extensions.
-/

open AlgebraicGeometry CategoryTheory Bridge434.Cech ZeroJoin
open scoped TensorProduct

namespace Positive.Whole

variable {K L : Type} [Field K] [Field L] {Z₀ Z' : Scheme.{0}}

/-- Positive dimension descends along any field extension, including infinite ones. -/
theorem positive_of_field_pullback {t : Z' ⟶ Z₀} {π' : Z' ⟶ Sp L} {π : Z₀ ⟶ Sp K}
    [LocallyOfFiniteType π] {i : K →+* L} (sq : IsPullback t π' π (Sp.map i))
    (hd : 0 < topologicalKrullDim Z') : 0 < topologicalKrullDim Z₀ := by
  by_contra! h₀
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h₀
  have hq : LocallyQuasiFinite π :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦ ⟨inferInstance⟩
  have : LocallyQuasiFinite π' := MorphismProperty.of_isPullback sq hq
  have := IsLocallyArtinian.of_locallyQuasiFinite π'
  exact (not_le.mpr hd) (topologicalKrullDim_zero_of_discreteTopology Z')

variable {S : Scheme.{0}} {D : Atlas S}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (ι : Z₀ ⟶ Sp (K ⊗[ℤ] U)) [IsClosedImmersion ι]

include T

/-- The chart's integral generators suffice for separated finite type and Noetherianity. -/
theorem chartK_sft_noetherian :
    IsSFT (ι ≫ Sp.map (Algebra.TensorProduct.includeLeft : K →ₐ[ℤ] K ⊗[ℤ] U).toRingHom) ∧
    AlgebraicGeometry.IsNoetherian Z₀ := by
  classical
  have : Algebra.FiniteType ℤ U := by
    refine ⟨⟨(Set.finite_range T.l).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    exact T.joint_adjoin
  let p := Sp.map (Algebra.TensorProduct.includeLeft : K →ₐ[ℤ] K ⊗[ℤ] U).toRingHom
  have : LocallyOfFiniteType p := by
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType K (K ⊗[ℤ] U))))
  have hπ : IsSFT (ι ≫ p) := {}
  have := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ p)
  have := QuasiCompact.compactSpace_of_compactSpace (ι ≫ p)
  exact ⟨hπ, {}⟩

/-- The closed chart version needs no extra finite type hypothesis on the projection. -/
theorem chartK_positive_of_pullback {t : Z' ⟶ Z₀} {π' : Z' ⟶ Sp L} {i : K →+* L}
    (sq : IsPullback t π'
      (ι ≫ Sp.map (Algebra.TensorProduct.includeLeft : K →ₐ[ℤ] K ⊗[ℤ] U).toRingHom) (Sp.map i))
    (hd : 0 < topologicalKrullDim Z') : 0 < topologicalKrullDim Z₀ := by
  have := (chartK_sft_noetherian T ι).1
  exact positive_of_field_pullback sq hd

#print axioms chartK_sft_noetherian
#print axioms positive_of_field_pullback
#print axioms chartK_positive_of_pullback

end Positive.Whole
