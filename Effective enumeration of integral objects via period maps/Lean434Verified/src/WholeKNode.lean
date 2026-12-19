import WholeKIdentify
import WholeKCompatibility
import WholeKRelative
import WholeNodeSaturation

/-! # From a geometric search node to the reduced saturated substack over K

The fibre compatibility and saturation obtained below are statements about
morphisms of schemes. In particular the factorization criterion on the arrow
scheme includes nonreduced test schemes. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)
  {Z : Scheme.{0}}

/-- Recover the node over the original field, closed in the relative atlas.
The recovered node comes with the specified geometric comparison, not merely
an assertion that some number-field model exists. -/
theorem node_over_K (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z]
    (hz : (ι ≫ scalarProjection U) ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p)
    (hd : 0 < topologicalKrullDim Z)
    (hs : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x)
    (he : ∃ L : List (MvPolynomial (Fin k) K),
      NodeImage T ι (L.map (MvPolynomial.map (inclQbar K).toRingHom))) :
    ∃ (Z₀ : Scheme.{0}) (π : Z₀ ⟶ Sp K) (α : Z₀ ⟶ D.U) (e : π ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift π α e)) (_ : AlgebraicGeometry.IsReduced Z₀)
      (_ : IsSFT π) (_ : 0 < topologicalKrullDim Z₀) (_ : NodeSaturated D α π) (t : Z ⟶ Z₀),
      IsPullback t (ι ≫ scalarProjection U) π (jointBase K) ∧ t ≫ α = ι ≫ chartProjection T := by
  obtain ⟨L,hL⟩ := he
  obtain ⟨Z₀,i,hi,hr,t,sq,ht⟩ := identify_K_node T ι L hL
  let π := i ≫ kScalarProjection K U
  let α := i ≫ kChartProjection T
  have hft : IsSFT π := (chartK_sft_noetherian T i).1
  have e : π ≫ b = α ≫ D.p := by
    apply field_base_cancel (IntermediateField.inclusion (nf_le_qbar K)).toRingHom sq
    change t ≫ (i ≫ kScalarProjection K U) ≫ b = t ≫ (i ≫ kChartProjection T) ≫ D.p
    rw [← Category.assoc,sq.w,Category.assoc,hz,← Category.assoc t,ht]
  have hclosed := chartK_relative_closed T i b e
  have hdim := chartK_positive_of_pullback T i
    (i := (IntermediateField.inclusion (nf_le_qbar K)).toRingHom) sq hd
  have ha := node_action T (chartSchFT T ι) ι rfl hs
  have hsat : NodeSaturated D α π := (nodeSaturated_iff D α π).mpr (node_action_over_K T i t ι sq ht ha)
  exact ⟨Z₀,π,α,e,hclosed,hr,hft,hdim,hsat,t,sq,ht⟩

#print axioms node_over_K
end
end Positive.Whole
