import Q473.CountBridge.GenericFiber
import Q473.CountBridge.SmoothReduced
import Q473.CountBridge.SplitRank

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {X B : Scheme.{u}} {good : VarietyProperty.{u}}

theorem genericBase_integral (β : B ⟶ ptSpec k)
    [Smooth β] [GeometricallyIrreducible β] : IsIntegral B := by
  have : Subsingleton (ptSpec k) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  exact integral_smooth_over_field β

/-- The precise geometric properties of a fibre needed at the generic point. -/
structure FiberProperties (good : VarietyProperty.{u}) {L : Type u} [Field L]
    {T : Scheme.{u}} (τ : T ⟶ ptSpec L) (e : ℕ) : Prop where
  eligible : good L T τ
  integral : IsIntegral T
  affine : IsAffine T
  separated : IsSeparated τ
  locallyFiniteType : LocallyOfFiniteType τ
  quasiCompact : QuasiCompact τ
  smooth : SmoothOfRelativeDimension e τ
  geometricallyIrreducible : GeometricallyIrreducible τ
  dimension : topologicalKrullDim T = e
  positive : 0 < topologicalKrullDim T

theorem geometricFiber_properties (x : X ⟶ B) (β : B ⟶ ptSpec k)
    [IsAffine X] [IsAffine B] (e : ℕ) (he : 0 < e)
    [SmoothOfRelativeDimension e x] [GeometricallyIrreducible x]
    (hg : (onParameters x β Set.univ).goodFibers good)
    {L : Type u} [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ B) :
    FiberProperties good (pullback.snd x b) e := by
  have : Subsingleton (ptSpec L) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of L)).injective
      (Subsingleton.elim (α := PrimeSpectrum L) _ _)⟩
  have : Smooth x := SmoothOfRelativeDimension.smooth e x
  have hint : IsIntegral (pullback x b) := integral_smooth_over_field (pullback.snd x b)
  have hd := dim_eq_smooth_over_field (pullback.snd x b) e
  refine ⟨good_geometricFiber x β hg b, hint, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hd, ?_⟩
  rw [hd]
  exact Nat.cast_pos.mpr he

theorem genericFiber_properties [IsIntegral B] (x : X ⟶ B) (β : B ⟶ ptSpec k)
    [IsAffine X] [IsAffine B] (e : ℕ) (he : 0 < e)
    [SmoothOfRelativeDimension e x] [GeometricallyIrreducible x]
    (hg : (onParameters x β Set.univ).goodFibers good) :
    FiberProperties good (pullback.snd x (geometricGenericPoint B)) e :=
  geometricFiber_properties x β e he hg (geometricGenericPoint B)

theorem genericFiber_of_smoothBase (x : X ⟶ B) (β : B ⟶ ptSpec k)
    [IsAffine X] [IsAffine B] [Smooth β] [GeometricallyIrreducible β]
    (e : ℕ) (he : 0 < e) [SmoothOfRelativeDimension e x] [GeometricallyIrreducible x]
    (hg : (onParameters x β Set.univ).goodFibers good) :
    letI : IsIntegral B := genericBase_integral β
    FiberProperties good (pullback.snd x (geometricGenericPoint B)) e := by
  letI : IsIntegral B := genericBase_integral β
  exact genericFiber_properties x β e he hg

end Q473.CountBridge
