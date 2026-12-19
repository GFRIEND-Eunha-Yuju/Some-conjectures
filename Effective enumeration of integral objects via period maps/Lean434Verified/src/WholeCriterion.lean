import WholeKNode
import WholeAtlasCertificate
import WholeFieldCompare

/-! # §3.2: applying Definition 3.1 to the nodes of the search

The hypothesis `CertificateCondition` quantifies over the actual closed
subschemes of the relative atlas over K. It has no reference to codes, point
tests, the equations in the search, or any choices made by the program. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Definition
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} (D : Atlas S) (b : Sp K ⟶ S)

/-- A single certificate after one finite extension, on a cartesian model of
that node. In particular even the action on the whole cover is defined over F. -/
def HasAtlasCertificate {Z₀ : Scheme.{0}} (α : Z₀ ⟶ D.U) (π : Z₀ ⟶ Sp K) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F)
    (ZF : Scheme.{0}) (u : ZF ⟶ Z₀) (πF : ZF ⟶ Sp F)
    (_ : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom))
    (A₀ : AtlasAction D (u ≫ α) πF), AtlasCertificate A₀

/-- Definition 3.1, on the given atlas, using the two projections of a
closed immersion into `Spec K ×_S D.U`. Saturation is equality of the two
inverse images as subfunctors, including all nonreduced test schemes. -/
def CertificateCondition : Prop :=
  ∀ (Z₀ : Scheme.{0}) (π : Z₀ ⟶ Sp K) (α : Z₀ ⟶ D.U) (e : π ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift π α e)] [AlgebraicGeometry.IsReduced Z₀],
    0 < topologicalKrullDim Z₀ → NodeSaturated D α π → HasAtlasCertificate D α π

end Definition

section Search
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- The certificate condition on K-substacks suffices for every call to the
search. Neither geometric reducedness nor a field of definition for the
modification, cover or arrows is imposed on the search node as an extra input. -/
theorem certificates_of_condition (hc : CertificateCondition D b) : Certificates T b := by
  intro Z ι hι hred hz hd hs he
  obtain ⟨Z₀,π,α,e,hc₀,hr₀,hft,hd₀,hs₀,t,sq,ht⟩ := node_over_K T b ι hz hd hs he
  obtain ⟨F,hF,hKF,ZF,u,πF,sf,A₀,H⟩ := hc Z₀ π α e hd₀ hs₀
  obtain ⟨f,hf,hu⟩ := compare_number_fields K F hKF sq sf
  have : LocallyOfFiniteType πF := MorphismProperty.of_isPullback sf
    (inferInstanceAs (LocallyOfFiniteType π))
  have : QuasiCompact πF := MorphismProperty.of_isPullback sf (inferInstanceAs (QuasiCompact π))
  have := LocallyOfFiniteType.isLocallyNoetherian πF
  have := QuasiCompact.compactSpace_of_compactSpace πF
  have : AlgebraicGeometry.IsNoetherian ZF := {}
  have ha : f ≫ u ≫ α = ι ≫ chartProjection T := by rw [← Category.assoc,hu,ht]
  exact certificate_of_atlas T hKF hf ha H

end Search
#print axioms certificates_of_condition
end
end Positive.Whole
