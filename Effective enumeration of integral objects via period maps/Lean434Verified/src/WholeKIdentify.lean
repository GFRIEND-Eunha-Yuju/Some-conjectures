import WholeKEquations
import WholeKAction
import WholeKBase
import WholeKFinite
import WholeGeometricReduced
import WholeNodeIso

/-! # Recover the specified geometric node by extension of its K equations

We identify the closed subschemes, not merely their supports: the scalar
extension of the radical K-model is reduced by geometric reducedness. The
isomorphism also compares the two scalar maps and the given atlas maps. -/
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
  {d w k : ℕ} (T : Chart D U A B d w k) {Z Z₀ : Scheme.{0}}

/-- Compute the functor of geometric points on a base-changed chart. -/
theorem onNode_over_K {ι : Z ⟶ Sp (qbar ⊗[ℤ] U)} {π : Z₀ ⟶ Sp K} {α : Z₀ ⟶ D.U}
    {t : Z ⟶ Z₀} (sq : IsPullback t (ι ≫ scalarProjection U) π (jointBase K))
    (ha : t ≫ α = ι ≫ chartProjection T) (x : Sp qbar ⟶ D.U) :
    OnNode T ι x ↔ ∃ v : Sp qbar ⟶ Z₀, v ≫ π = jointBase K ∧ v ≫ α = x := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z ≫ t,?_,?_⟩
    · rw [Category.assoc,sq.w,← Category.assoc,← Category.assoc,hz,chartPoint_scalar,
        Category.id_comp]
    · rw [Category.assoc,ha,← Category.assoc,hz,chartPoint_proj]
  · rintro ⟨v,hv,he⟩
    have h : v ≫ π = 𝟙 _ ≫ jointBase K := by rw [hv,Category.id_comp]
    let z := sq.lift v (𝟙 _) h
    have hz : z ≫ t = v := sq.lift_fst ..
    have hs : (z ≫ ι) ≫ scalarProjection U = 𝟙 _ := by
      rw [Category.assoc]; exact sq.lift_snd ..
    have ht : (z ≫ ι) ≫ chartProjection T = x := by
      rw [Category.assoc,← ha,← Category.assoc,hz,he]
    refine ⟨z, ?_⟩
    simpa only [ht] using (chartPoint_inverse T (z ≫ ι) hs).symm

/-- A reduced geometric node defined by K-equations descends as a closed
subscheme. This does not use saturation or the dimension assumption. -/
theorem identify_K_node (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z] (L : List (MvPolynomial (Fin k) K))
    (he : NodeImage T ι (L.map (MvPolynomial.map (inclQbar K).toRingHom))) :
    ∃ (Z₀ : Scheme.{0}) (i : Z₀ ⟶ Sp (K ⊗[ℤ] U)) (_ : IsClosedImmersion i)
      (_ : AlgebraicGeometry.IsReduced Z₀) (t : Z ⟶ Z₀),
      IsPullback t (ι ≫ scalarProjection U) (i ≫ kScalarProjection K U) (jointBase K) ∧
      t ≫ i ≫ kChartProjection T = ι ≫ chartProjection T := by
  obtain ⟨Z₀,i,hi,hr,heq⟩ := k_equations T L
  let π := i ≫ kScalarProjection K U
  let α := i ≫ kChartProjection T
  have hft : IsSFT π := (chartK_sft_noetherian T i).1
  obtain ⟨Z',ι',hi',u,sq,ha⟩ := exists_closed_chart_baseChange T i
  change IsPullback u (ι' ≫ scalarProjection U) π (jointBase K) at sq
  change u ≫ α = ι' ≫ chartProjection T at ha
  have : AlgebraicGeometry.IsReduced Z' := isReduced_field_baseChange
    (i := (IntermediateField.inclusion (nf_le_qbar K)).toRingHom) sq
  have same : ∀ x, OnNode T ι x ↔ OnNode T ι' x := fun x ↦
    (he x).symm.trans ((heq x).trans (onNode_over_K T sq ha x).symm)
  obtain ⟨e,he'⟩ := exists_iso_of_onNode_iff T ι ι' same
  refine ⟨Z₀,i,hi,hr,e.hom ≫ u,?_,?_⟩
  · refine sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · rw [← he']; simp
    · simp [π]
    · simp
  · change (e.hom ≫ u) ≫ α = _
    rw [Category.assoc,ha,← Category.assoc,he']

#print axioms onNode_over_K
#print axioms identify_K_node
end
end Positive.Whole
