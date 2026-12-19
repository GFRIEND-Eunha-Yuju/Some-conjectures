import WholeComplexSpecialization
import WholeGeometricCertificate

/-! # The complex-window premise for Definition 3.1

Both field extensions are taken on the fixed modification. The only extra
geometric data are the complex cover and its invariant window, not a model
for them or a hyperplane section. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z} [NumberField K]

namespace NormalModification
variable (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization

/-- First pull back the modification to the algebraic closure, then to ℂ.
This does not assert that normalization commutes with base change. -/
def Complex : Prop :=
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  let v := pullback.fst (p ≫ z) (jointBase K)
  let t := pullback.snd (p ≫ z) (jointBase K)
  let d := Sp.map (algebraMap qbar ℂ)
  ComplexWindow ((M.action.baseChange s).baseChange (IsPullback.of_hasPullback t d))
    (pullback.fst t d ⁻¹ᵁ (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)))

variable [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
    [IsAffineHom z] [LocallyOfFiniteType z]

theorem geometric_of_complex (e : z ≫ b = α ≫ D.p) (h : M.Complex) : M.Geometric := by
  have := M.finite
  have : IsSFT (p ≫ z) := {}
  let N : SchFT qbar := ⟨_,pullback.snd (p ≫ z) (jointBase K)⟩
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  let v := pullback.fst (p ≫ z) (jointBase K)
  have ea : (v ≫ p ≫ α) ≫ D.p = N.π ≫ jointBase K ≫ b := by
    rw [Category.assoc,Category.assoc,← e,← Category.assoc p,← Category.assoc,s.w,Category.assoc]
  exact geometric_of_complex_patch (Z := N) ea (M.action.baseChange s) (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)) h

theorem certificate_of_complex (e : z ≫ b = α ≫ D.p) (h : M.Complex) :
    HasAtlasCertificate D α z := M.certificate_of_geometric (M.geometric_of_complex e h)
end NormalModification

/-- Quantification is over reduced closed saturated nodes of positive dimension.
No effective code for a complex window is required. -/
def ComplexPatches (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z →
    ∀ [IsAffine Z] [LocallyOfFiniteType z] (A : AtlasAction D α z) (M : NormalModification A),
      M.O = z.smoothLocus → 0 < topologicalKrullDim M.O.ι.normalization → M.Complex

theorem geometric_patches_of_complex [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    [QuasiCompact D.t] [QuasiSeparated D.t] (h : ComplexPatches D b) : GeometricPatches D b := by
  intro Z z α e hz hr hd hs ha hft A M hM hN
  have := node_isAffineHom e
  exact M.geometric_of_complex e (h Z z α e hd hs A M hM hN)

theorem condition_of_complex [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    [QuasiCompact D.t] [QuasiSeparated D.t] (h : ComplexPatches D b) : CertificateCondition D b :=
  condition_of_geometric (geometric_patches_of_complex h)

section Search
variable {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) {b : Sp K ⟶ (placeOpen K s).toScheme}

include T in
theorem chart_condition_of_complex (h : ComplexPatches D b) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  exact condition_of_complex h

theorem certificates_of_complex (h : ComplexPatches D b) : Certificates T b :=
  certificates_of_condition T b (chart_condition_of_complex T h)
end Search

#print axioms NormalModification.geometric_of_complex
#print axioms NormalModification.certificate_of_complex
#print axioms geometric_patches_of_complex
#print axioms condition_of_complex
#print axioms chart_condition_of_complex
#print axioms certificates_of_complex
end
end Positive.Whole
