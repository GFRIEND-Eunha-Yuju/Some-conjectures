import TestSplit53Ideal
import TestProd49

/-! # A normal equivariant comparison, without an action on the smooth model

One may multiply the ideal of an ordinary resolution by any ideal Cartier
on the good open. Its product blowup need not be smooth or normal. We test
only the closed points of the target pullback lying over the bad locus. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace Topology
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre Q478.Cover OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
open private arrow_cartier_canonical from TestSplit53Ideal
variable {X Z M S : Scheme.{0}}

/-- Even on a reducible scheme with singular crossings, schematic density
    of the good open supplies the non-zero-divisor part of the Cartier test. -/
theorem cartier_iff_closed_reduced [AlgebraicGeometry.IsReduced X]
    [IsLocallyNoetherian X] [JacobsonSpace X] {U : X.Opens} (d : Dense (U : Set X))
    {I : X.IdealSheafData} (c : (I.comap U.ι).IsCartier) :
    I.IsCartier ↔ ∀ x ∈ closedPoints X, x ∉ U → ∃ a : X.Os x, I.stalk x = Ideal.span {a} := by
  constructor
  · intro h x _ _
    obtain ⟨a,_,e⟩ := h.principal x
    exact ⟨a,e⟩
  intro h
  have : IsDominant U.ι := ⟨by rw [DenseRange,U.range_ι]; exact d⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  refine isCartier_of_comap U.ι U.ι.ker_eq_bot c (fg _) fun x ↦ ?_
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨a,ha⟩ : ∃ a : X.Os y, I.stalk y = Ideal.span {a} := by
    by_cases hU : y ∈ U
    · let v : U.toScheme := ⟨y,hU⟩
      have hv := c.principal v
      rw [stalk_comap] at hv
      obtain ⟨b,_,e⟩ := PrincipalCartier.of_map _ (U.ι.bijective_mapOs v) hv
      exact ⟨b,e⟩
    · exact h y hc hU
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  have eq := ((fg I).fgAt y).eventually_eq (fgAt_span_singleton hs) ha
  obtain ⟨G,hG,op,gy⟩ := mem_nhds_iff.mp eq
  exact ⟨s x,hG ((specializes_iff_mem_closure.mpr hy).mem_open op gy)⟩

/-- A reduced modification mapping to the blowup of `I` principalizes `I`
    when `I` is Cartier on the dense open left unchanged. -/
theorem cartier_of_comparison [AlgebraicGeometry.IsReduced X] [IsLocallyNoetherian X]
    {p : X ⟶ Z} {O : Z.Opens} [IsIso (p ∣_ O)]
    (d : Dense ((p ⁻¹ᵁ O : X.Opens) : Set X)) {I : Z.IdealSheafData}
    (c : (I.comap O.ι).IsCartier) {r : M ⟶ Z} (b : I.IsBlowup r)
    {m : X ⟶ M} (e : m ≫ r = p) : (I.comap p).IsCartier := by
  let V := p ⁻¹ᵁ O
  have : IsDominant V.ι := ⟨by rw [DenseRange,V.range_ι]; exact d⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant V.ι
  apply isCartier_of_comap V.ι V.ι.ker_eq_bot _ (fg _) _
  · unfold V
    rw [← comap_comp,← morphismRestrict_ι,comap_comp]
    exact c.comap _
  · intro x
    obtain ⟨a,_,h⟩ := b.isCartier.principal (m x)
    rw [← e,comap_comp,stalk_comap,h,Ideal.map_span,image_singleton]
    exact ⟨_,rfl⟩

variable {D : Atlas S} [GroupoidLaws D] {a : Z ⟶ D.U}
  {K : IntermediateField ℚ ℂ} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]

/-- A closed-point criterion for the existence of an equivariant normal
    stage dominating a specified blowup. Neither ideal is assumed stable. -/
theorem comparison_iff_product [AlgebraicGeometry.IsReduced Z] [IsAffine Z]
    (A : AtlasAction D a z) {I : Z.IdealSheafData} (c : (I.comap z.smoothLocus.ι).IsCartier)
    {p : M ⟶ Z} (b : I.IsBlowup p) :
    (∃ (L : ArithmeticStage A) (m : L.X ⟶ M), nnNormal L.X ∧ m ≫ p = L.p) ↔
    ∃ H : Z.IdealSheafData, (H.comap z.smoothLocus.ι).IsCartier ∧
      ∀ x ∈ closedPoints (pullback D.t ((I * H).π ≫ a) : Scheme.{0}),
        (pullback.snd D.t ((I * H).π ≫ a) ≫ (I * H).π) x ∉ z.smoothLocus →
        ∃ t, ((I * H).comap (actionPullbackMap D.t a (I * H).π rfl ≫ A.act)).stalk x = Ideal.span {t} := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsQuasiProjective z := IsQuasiProjective.of_affine _
  have hd := z.dense_smoothLocus_of_perfectField
  constructor
  · rintro ⟨L,m,hn,e⟩
    have := IsProjective.isProper L.p
    have := LocallyOfFiniteType.isLocallyNoetherian (L.p ≫ z)
    have : AlgebraicGeometry.IsReduced L.X := by
      refine @isReduced_of_isReduced_stalk L.X fun x ↦ ?_
      have : IsDomain (L.X.presheaf.stalk x) := (hn x).1
      infer_instance
    obtain ⟨H,_,hc,bh⟩ := modification_blowup L.p hd L.dense
    have bp : (I * H).IsBlowup L.p := by
      constructor
      · rw [comap_mul]
        exact (cartier_of_comparison L.dense c b e).mul bh.isCartier
      · intro Y f h
        exact bh.universal f (Prod49.isCartier_comap_of_dvd (dvd_mul_left H I) h)
    have he : ((I * H).comap (actionPullbackMap D.t a L.p rfl ≫ A.act)).IsCartier := by
      have := L.B.source_etale
      rw [Equivariant.operator L.eqv rfl,comap_comp]
      exact bp.isCartier.comap _
    have ha := arrow_cartier_canonical A bp he
    refine ⟨H,hc,fun x _ _ ↦ ?_⟩
    obtain ⟨t,_,ht⟩ := ha.principal x
    exact ⟨t,ht⟩
  rintro ⟨H,hc,g⟩
  let J := I * H
  have cj : (J.comap z.smoothLocus.ι).IsCartier := by
    unfold J; rw [comap_mul]; exact c.mul hc
  have := J.isBlowup_π.isProjective (fg _) z
  have := IsProjective.isProper J.π
  have := Incidence49.blowup_isIso_on cj
  have := LocallyOfFiniteType.isLocallyNoetherian (J.π ≫ z)
  have := blowup_reduced J.isBlowup_π
  let q := pullback.snd D.t (J.π ≫ a)
  have := Smooth.isReduced q
  have := LocallyOfFiniteType.jacobsonSpace (q ≫ J.π ≫ z)
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ J.π ≫ z)
  have d : Dense ((J.π ⁻¹ᵁ z.smoothLocus : J.blowup.Opens) : Set J.blowup) := lift_dense J.isBlowup_π hd
  have dq : Dense (((q ≫ J.π) ⁻¹ᵁ z.smoothLocus : (pullback D.t (J.π ≫ a)).Opens) : Set (pullback D.t (J.π ≫ a) : Scheme.{0})) :=
    d.preimage q.isOpenMap
  have ar := (cartier_iff_closed_reduced dq (cartier_on_arrows A A.smooth_saturated cj)).mpr g
  obtain ⟨B,eqv,_⟩ := (action_iff_cartier A A.smooth_saturated d J.isBlowup_π).mpr ar
  let R : ArithmeticStage A := ⟨_,J.π,B,eqv,d⟩
  obtain ⟨L,u,hn,_,_,hu,_⟩ := R.normal_refinement
  have div : I ∣ J := dvd_mul_right I H
  refine ⟨L,u ≫ Prod49.factorLift J.isBlowup_π b div,hn,?_⟩
  rw [Category.assoc,Prod49.factorLift_fac]
  exact hu

#print axioms cartier_iff_closed_reduced
#print axioms cartier_of_comparison
#print axioms comparison_iff_product
end Positive.Whole.Split53
end
