import WholePartrec
import ComplexDimension

/-! # Positive dimension and sections of a closed arithmetic chart

The chart generators give the finite type structure directly. The equivalence between
positive dimension and infinitely many sections needs neither reducedness nor equations.
The arithmetic fibre and saturation enter only when applying the period step.
-/

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Over `qbar`, finitely many sections would give finitely many closed points. -/
theorem dimension_infinite (Z : SchFT qbar) (hd : 0 < topologicalKrullDim Z.X) :
    Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _} := by
  intro hf
  have : Finite {z : Sp qbar ⟶ Z.X // z ≫ Z.π = 𝟙 _} := Set.finite_coe_iff.mpr hf
  let f : Z.ratPt → {z : Sp qbar ⟶ Z.X // z ≫ Z.π = 𝟙 _} :=
    fun x ↦ ⟨(Z.sectionEquiv x).hom, (Z.sectionEquiv x).over⟩
  have hfin : Finite Z.ratPt := Finite.of_injective f (by
    intro x y h
    apply Z.sectionEquiv.injective
    apply SFT.Hom.ext
    exact congrArg Subtype.val h)
  exact (not_le.mpr hd) ((Output.FiniteAtlas.finite_ratPt_iff_dimension Z).mp hfin)

theorem dimension_iff_infinite (Z : SchFT qbar) :
    0 < topologicalKrullDim Z.X ↔ Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _} :=
  ⟨dimension_infinite Z, infinite_dimension Z⟩

section Chart
variable {S : Scheme.{0}} {D : Atlas S}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]

/-- The actual closed chart with its scalar projection, without a separate presentation. -/
abbrev chartSchFT : SchFT qbar := by
  classical
  have : Algebra.FiniteType ℤ U := by
    refine ⟨⟨(Set.finite_range T.l).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    exact T.joint_adjoin
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr
        (inferInstanceAs (Algebra.FiniteType qbar (qbar ⊗[ℤ] U))))
  have : IsSFT (ι ≫ scalarProjection U) := by exact {}
  exact ⟨Z, ι ≫ scalarProjection U⟩

include T in
/-- The section hypothesis used by `PlaceFiber.CoversAlgebraicAt` on this chart. -/
theorem chart_dimension_infinite (hd : 0 < topologicalKrullDim Z) :
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} :=
  dimension_infinite (chartSchFT T ι) hd

end Chart

section Certificates
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Change only the dimension test in `Certificates`, retaining the equations over `K`. -/
theorem certificates_iff_infinite : Certificates T b ↔
    ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
      [AlgebraicGeometry.IsReduced Z],
      (ι ≫ scalarProjection U) ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p →
      Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} →
      (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
      (∃ f : List (MvPolynomial (Fin k) K),
        NodeImage T ι (f.map (MvPolynomial.map (inclQbar K).toRingHom))) → Certificate T ι := by
  constructor
  · intro cover Z ι hι hred hz hi
    exact cover Z ι hz (infinite_dimension (chartSchFT T ι) hi)
  · intro cover Z ι hι hred hz hd
    exact cover Z ι hz (chart_dimension_infinite T ι hd)

variable [GroupoidLaws D]

/-- Apply the existing period step directly to a positive-dimensional closed fibre chart. -/
theorem complex_of_dimension (step : PlaceFiber.PeriodStepAt D (jointBase K ≫ b))
    {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z]
    (hz : (ι ≫ scalarProjection U) ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p)
    (hd : 0 < topologicalKrullDim Z)
    (hs : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) :
    ComplexNode (D := D) (chartSchFT T ι) (ι ≫ chartProjection T) :=
  PlaceFiber.complex_of_period T b step (chartSchFT T ι) ι rfl hz
    (chart_dimension_infinite T ι hd) hs

end Certificates

#print axioms dimension_infinite
#print axioms dimension_iff_infinite
#print axioms chartSchFT
#print axioms chart_dimension_infinite
#print axioms certificates_iff_infinite
#print axioms complex_of_dimension

end
end Positive.Whole
