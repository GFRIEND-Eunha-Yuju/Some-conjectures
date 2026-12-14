import Q473.Variety.Spec
import Q473.Division.ReducedProduct

/-! Reducedness of the kernel pair for descent along a field extension. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
open scoped TensorProduct

namespace Q473.DepthBridge

/-- Each tensor is defined over a finitely generated subalgebra of the
second field. Such a subalgebra is a domain of finite type, so its spectrum
is geometrically reduced in characteristic zero. -/
private theorem reduced_tensor_fields (K L E : Type) [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra K E] :
    _root_.IsReduced (L ⊗[K] E) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have : Algebra.FiniteType K B := B.fg_iff_finiteType.mp hB
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change RingHom.FiniteType (algebraMap K B)
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have := Q473.Division.geometrically_reduced_of_char_zero
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))
  exact (affine_isReduced_iff (CommRingCat.of (L ⊗[K] B))).mp
    (isReduced_of_isOpenImmersion (pullbackSpecIso K L B).inv)

/-- The morphism of spectra for any extension of a characteristic zero
field has geometrically reduced fibres. -/
theorem geometrically_reduced_extension (K L : Type) [Field K] [CharZero K]
    [Field L] [Algebra K L] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro E _ _
  have := reduced_tensor_fields K L E
  exact isReduced_of_isOpenImmersion (pullbackSpecIso K L E).hom

/-- The first base change is smooth over the larger field. Its local
Noetherianity lets us apply flat geometric reducedness to the second
projection in the kernel pair. -/
theorem reduced_extension_pair {K : Type} [Field K] [CharZero K]
    (L : Type) [Field L] [Algebra K L] {X : Scheme.{0}}
    (x : X ⟶ Spec (.of K)) [Smooth x] :
    let p := pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    AlgebraicGeometry.IsReduced (pullback p p) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : GeometricallyReduced g := geometrically_reduced_extension K L
  have : IsLocallyNoetherian (pullback x g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd x g)
  have : AlgebraicGeometry.IsReduced (pullback x g) :=
    Q473.CountBridge.reduced_smooth_over_field (pullback.snd x g)
  change AlgebraicGeometry.IsReduced (pullback (pullback.fst x g) (pullback.fst x g))
  infer_instance

/-- The kernel pair of the geometric base change of a smooth scheme is reduced. -/
theorem reduced_geo_pair {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (x : X ⟶ Spec (.of K)) [Smooth x] :
    let p := pullback.fst x (geometricSpec K).hom
    AlgebraicGeometry.IsReduced (pullback p p) :=
  reduced_extension_pair (AlgebraicClosure K) x

end Q473.DepthBridge
