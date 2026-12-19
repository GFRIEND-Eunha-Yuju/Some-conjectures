import WholeCartesianSheet
import WholePositiveNode
import WholeCriterion

/-! # Applying the normalization construction to the search nodes

The remaining geometric condition is separated from all choices in the
arithmetic search. In particular a different finite extension is allowed for
each node. The comparison over this extension still has to be constructed
from period data; this file does not assume a certificate or an algorithm.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}

/-- It suffices to produce the comparison after some finite extension,
on the normalization relative to the smooth locus of the base changed node. -/
def ExtensionWindows (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z₀ : Scheme.{0}) (z : Z₀ ⟶ Sp K) (α : Z₀ ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z₀],
    0 < topologicalKrullDim Z₀ → NodeSaturated D α z →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
    let t := Sp.map (IntermediateField.inclusion h).toRingHom
    let π := pullback.snd z t
    ∀ [IsAffine (pullback z t)] [LocallyOfFiniteType π] [AlgebraicGeometry.IsReduced (pullback z t)]
      (A : AtlasAction D (pullback.fst z t ≫ α) π) (M : NormalModification A),
      M.O = π.smoothLocus → 0 < topologicalKrullDim M.O.ι.normalization → M.CartesianWindow

/-- All construction prior to the comparison and after it is uniform.
The normalization and the entire tower in `AtlasCertificate` are over F. -/
theorem condition_of_windows [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (h : ExtensionWindows D b) : CertificateCondition D b := by
  intro Z₀ z α e hz hr hd hs
  obtain ⟨F,hF,hle,hw⟩ := h Z₀ z α e hd hs
  let t := Sp.map (IntermediateField.inclusion hle).toRingHom
  have sq := IsPullback.of_hasPullback z t
  obtain ⟨ha,_,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  obtain ⟨hπ,A,M,hO⟩ := normal_modification_baseChange e hs sq
  have := M.finite
  have := M.onto
  have hdim := positive_of_dominant_finite M.O.ι.fromNormalization
    (positive_number_field_pullback sq hd)
  have hc := M.certificate_of_sheet (M.sheet_of_cartesian (hw A M hO hdim))
  exact ⟨F,hF,hle,_,_,_,sq,A,hc⟩

section Search
variable {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) {b : Sp K ⟶ (placeOpen K s).toScheme}

include T in
/-- A chart supplies both projection properties in the preceding construction. -/
theorem chart_condition_of_windows (h : ExtensionWindows D b) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  exact condition_of_windows h

theorem certificates_of_windows [NumberField K] (h : ExtensionWindows D b) : Certificates T b :=
  certificates_of_condition T b (chart_condition_of_windows T h)

end Search
#print axioms condition_of_windows
#print axioms chart_condition_of_windows
#print axioms certificates_of_windows
end
end Positive.Whole
