import PositiveNNGlue
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.AlgebraicGeometry.SectionFields.Constants
import OAI.AlgebraicGeometry.SectionFields.EffectiveSystems

/-! # The given resolution as an effective-base birational model

The common dense open identifies the actual pullback on function fields.
Neither the scheme nor its map is replaced by a chosen isomorphic copy. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5000
namespace Positive.Point57

variable {X I : Scheme.{0}}

/-- Connectedness and normal stalks suffice; no integrality input is required. -/
abbrev baseVariety (π : X ⟶ Sp ℂ) [IsSFT π] [ConnectedSpace X] (hn : nnNormal X) :
    ComplexVariety where
  scheme := X
  structural := π
  integral := by
    have := LocallyOfFiniteType.isLocallyNoetherian π
    exact Scheme.isIntegral_of_domain fun x ↦ (hn x).1
  finiteType := inferInstance
  quasiCompact := inferInstance

theorem base_normal (π : X ⟶ Sp ℂ) [IsSFT π] [ConnectedSpace X] (hn : nnNormal X) :
    (baseVariety π hn).IsNormal := fun x ↦ (hn x).2

/-- Cancel restriction to the dense open after pulling back along `p`. -/
private theorem pullback_bijective {Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ X) [IsDominant p] (j : I ⟶ Y) [IsOpenImmersion j]
    [IsOpenImmersion (j ≫ p)] (hj : DenseRange j) :
    Function.Bijective (functionFieldPullback p) := by
  have : Nonempty I := hj.nonempty
  have := isIntegral_of_isOpenImmersion j
  have : IsDominant j := ⟨hj⟩
  have bij := functionFieldPullback_bijective_of_open (j ≫ p)
  rw [functionFieldPullback_comp] at bij
  refine ⟨(functionFieldPullback p).injective, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := bij.surjective (functionFieldPullback j y)
  exact ⟨x, (functionFieldPullback j).injective hx⟩

/-- The induced field isomorphism respects the structural maps from ℂ. -/
private def inducedEquiv {B Y : ComplexVariety} (p : Y.scheme ⟶ B.scheme) [IsDominant p]
    (h : p ≫ B.structural = Y.structural) (hb : Function.Bijective (functionFieldPullback p)) :
    B.scheme.functionField ≃ₐ[ℂ] Y.scheme.functionField :=
  { RingEquiv.ofBijective (functionFieldPullback p) hb with
    commutes' := by
      intro c
      change functionFieldPullback p (constantToFunctionField ℂ B.structural c) =
        constantToFunctionField ℂ Y.structural c
      rw [functionFieldPullback_constant, h] }

variable {π : X ⟶ Sp ℂ} [IsSFT π] [ConnectedSpace X] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Use the original `P.Y`, `P.π` and `p`, including for the induced field pullback. -/
abbrev resolutionModel (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X) :
    BirationalModel (baseVariety π hn) := by
  have : IsIntegral X := (baseVariety π hn).integral
  have : Nonempty I := hd.nonempty
  have := isIntegral_of_isOpenImmersion i
  have : ConnectedSpace P.Y := by
    rw [connectedSpace_iff_univ, ← P.dense.closure_eq]
    exact (isConnected_range P.j.continuous).closure
  have := P.π.isIntegral_of_smooth
  let Y : ComplexVariety := ⟨P.Y, P.π, inferInstance, inferInstance, IsQuasiProjective.quasiCompact⟩
  have : IsDominant (P.j ≫ p) := by rw [hp.comm]; exact ⟨hd⟩
  have := IsDominant.of_comp P.j p
  have : IsOpenImmersion (P.j ≫ p) := by rw [hp.comm]; infer_instance
  exact {
    variety := Y
    normal := normal_of_smooth P.π
    morphism := p
    proper := @IsProjective.isProper _ _ p hp.projective
    over_base := hp.over
    dominant := inferInstanceAs (IsDominant p)
    fieldEquiv := inducedEquiv (B := baseVariety π hn) (Y := Y) p hp.over
      (pullback_bijective p P.j P.dense)
    induced := rfl }

theorem resolution_smooth (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X) :
    Smooth (resolutionModel hp hd hn).variety.structural := P.snc.smooth

@[simp] theorem resolution_morphism (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X) :
    (resolutionModel hp hd hn).morphism = p := rfl

#print axioms baseVariety
#print axioms base_normal
#print axioms resolutionModel
#print axioms resolution_smooth
#print axioms resolution_morphism
end Positive.Point57
