import ArithmeticCanonical
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# §7.1: the two arithmetic models and the locus detected by the period map

In `../../reports/paper.txt`, lines 655–659 are the statement. `Examples.surface`,
`surfaceFibres`, `cone`, `coneFibre` fix the actual affine models and their relative
sizes. `sections`, `powers`, `points` are the two sequences of integral sections
and distinct rational generic fibres (661–664); `surfacePeriod`, `conePeriod` and
`finiteResolved` concern finite fibres and lifting, with the obstruction on the
original bases, not their resolutions. Arithmetic normality concerns the invariant
ring over Z[1/6]. As in 747–776, the computation with the canonical square and
log discrepancies is on the complex fibre. The conditional minimality discussion
(778–783) is separate from the existence theorem.
-/

noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading
open scoped TensorProduct nonZeroDivisors
open ComplexFibre (D)
open private ft_X from ConeBirational
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

/-- The scheme supports, not just analytic points or rational sections, are distinct. -/
theorem cone_support_injective :
    Function.Injective (fun n => (cx (PeriodJoint.power n)).val.support) := by
  intro m n he
  apply PeriodJoint.sample_injective
  apply PeriodJoint.complexify_injective
  exact Subtype.ext (Scheme.pt.rational_ext πX (cx (PeriodJoint.power m)).property
    (cx (PeriodJoint.power n)).property he)

private lemma generic_mem_closure {X : Type} [TopologicalSpace X] [QuasiSober X]
    [TopologicalSpace.NoetherianSpace X] (S : Set X) (hS : S.Infinite) (g : X)
    (hc' : ∀ x ∈ closure S, x ≠ g → IsClosed ({x} : Set X)) : g ∈ closure S := by
  by_contra hn
  obtain ⟨C,hC,hcl,hir,he⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      (show IsClosed (closure S) from isClosed_closure)
  have hfin : (closure S).Finite := by
    rw [he]
    apply hC.sUnion
    intro T hT
    obtain ⟨x,hx⟩ := QuasiSober.sober (hir T hT) (hcl T hT)
    have hxc : x ∈ closure S := by rw [he]; exact Set.mem_sUnion_of_mem hx.mem hT
    have hc := hc' x hxc (fun e => hn (e ▸ hxc))
    rw [← show closure ({x} : Set X) = T from hx, hc.closure_eq]
    exact Set.finite_singleton _
  exact hS (hfin.subset subset_closure)

/-- Positive powers of two are Zariski dense in the entire geometric singular
curve, even at the generic point of the centre of the exceptional prime. -/
theorem cone_powers_closure :
    closure (Set.range fun n => (cx (PeriodJoint.power n)).val.support) =
      (Glue.vertexIdealX.support : Set (Sp D)) := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have : AlgebraicGeometry.IsNoetherian (Sp D) := AlgebraicGeometry.IsNoetherian.mk
  let S : Set (Sp D) := Set.range fun n => (cx (PeriodJoint.power n)).val.support
  have hsub : closure S ⊆ (Glue.vertexIdealX.support : Set (Sp D)) :=
    closure_minimal (by rintro _ ⟨n,rfl⟩; exact (theorem_7_1.exceptional _).1)
      Glue.vertexIdealX.support.isClosed
  have hmem := generic_mem_closure S (Set.infinite_range_of_injective cone_support_injective)
    (Index.f Exceptional.η) (fun x hx => Exceptional.closed_of_strict x (hsub hx))
  refine Set.Subset.antisymm hsub ?_
  intro x hx
  have hs := (Exceptional.centre_iff x).mpr (fun hr => (Singularity.regular_local_iff x).mp hr hx)
  exact hs.mem_closed isClosed_closure hmem

/-- The closed vertex defined by the geometric resolution is exactly the image
of the base changed arithmetic multiplicative group, on *all* scheme points. -/
theorem cone_vertex_range : Set.range ComplexFibre.vertexInclusion =
    (Glue.vertexIdealX.support : Set (Sp D)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    rw [Glue.vertexIdealX, Scheme.IdealSheafData.support_comap]
    change base (ComplexFibre.vertexInclusion p) ∈ (Sp.ideal Q478.Cone.QuotientModel.Resolution.center).support
    rw [Sp.mem_support_ideal]
    intro a ha
    change vertexMap a = 0 at ha
    change fibreVertexMap ℂ (1 ⊗ₜ[sixthRing] a) ∈ p.asIdeal
    rw [fibreVertexMap_tmul, ha, TensorProduct.tmul_zero, map_zero]
    exact Ideal.zero_mem _
  · rw [← cone_powers_closure]
    have := ComplexFibre.vertex_closed
    refine closure_minimal ?_ ComplexFibre.vertexInclusion.isClosedEmbedding.isClosed_range
    rintro _ ⟨n,rfl⟩
    change (cx (PeriodJoint.power n)).val.support ∈ Set.range ComplexFibre.vertexInclusion
    rw [cx, PeriodJoint.unit_vertex]
    exact ⟨(ComplexFibre.vertexParam (PeriodJoint.value (PeriodJoint.power n))).val.support,rfl⟩

private theorem curve_dim {R : Type} [CommRing R] {X : Scheme.{0}} (i : Sp R ⟶ X)
    [IsClosedImmersion i] (h : ringKrullDim R = 1) :
    topologicalKrullDim (Set.range i) = 1 := by
  let e := i.isClosedEmbedding.toIsEmbedding.toHomeomorph
  rw [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum R) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, h]

/-- The threefold misses the isolated-singularity alternative of §6. -/
theorem cone_singular_dim :
    topologicalKrullDim {x : Sp D | ¬ IsRegularLocalRing ((Sp D).Os x)} = 1 := by
  have h : {x : Sp D | ¬ IsRegularLocalRing ((Sp D).Os x)} = Set.range ComplexFibre.vertexInclusion := by
    rw [cone_vertex_range]
    ext x
    exact (not_congr (Singularity.regular_local_iff x)).trans not_not
  have := ComplexFibre.vertex_closed
  rw [h]
  apply curve_dim ComplexFibre.vertexInclusion
  rw [laurent_krullDim, ringKrullDim_eq_zero_of_field, zero_add]

/-! ## Arithmetic flatness, not just dimension counts on the fibres -/

private theorem split_flat {A : Type} [CommRing A] [IsDomain A]
    (i : Ground →+* A) (r : A →+* Ground) (e : r.comp i = RingHom.id Ground) :
    i.FaithfullyFlat := by
  have := sixth_away
  have : IsDedekindDomain Ground := IsLocalization.isDedekindDomain ℤ
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (6 : ℤ) ≠ 0)) Ground
  let _ := i.toAlgebra
  have inj : Function.Injective i := Function.LeftInverse.injective
    (show Function.LeftInverse r i from fun a => DFunLike.congr_fun e a)
  have : Module.IsTorsionFree Ground A := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a b h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp_left fun h0 => inj (h0.trans (map_zero i).symm)
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨show Module.Flat Ground A from inferInstance, fun p => ⟨PrimeSpectrum.comap r p, ?_⟩⟩
  rw [← PrimeSpectrum.comap_comp_apply, e, PrimeSpectrum.comap_id]

/-- Both structure morphisms are faithfully flat and finitely presented over
Z[1/6]. This uses the arithmetic domains and their actual split sections. -/
theorem arithmetic_flat_presented :
    ((constX Ground).FaithfullyFlat ∧ (constX Ground).FinitePresentation) ∧
    ((algebraMap Ground QuotientRing).FaithfullyFlat ∧
      (algebraMap Ground QuotientRing).FinitePresentation) := by
  have : IsNoetherianRing Ground := is_noetherian_subring_closure _ (Set.finite_singleton _)
  have := Joint.ground_resolution.normalization.domain
  have := theorem_7_1_arithmetic.2.1
  refine ⟨⟨split_flat _ (sectionAt 1) (RingHom.ext (sectionAt_const 1)), ?_⟩,
    split_flat _ (integralPoint 0).toRingHom (RingHom.ext (integralPoint 0).commutes),
    RingHom.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mpr quotient_finiteType)⟩
  have h : (constB Ground).FiniteType := RingHom.FiniteType.of_finitePresentation
    (((base_smooth (Punctured Ground)).comp (punct_smooth Ground)).isStandardSmooth.smooth.finitePresentation)
  have hi : (iX Ground).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  exact RingHom.FinitePresentation.of_finiteType.mp (hi.comp h)

/-- Geometric fibres over *every* field over the arithmetic base. In particular,
normality of the cone is not restricted here to the rational or complex fibre. -/
theorem arithmetic_field_fibres (K : Type) [Field K] [Algebra Ground K] :
    (IsDomain (XRing K) ∧ ¬ IsIntegrallyClosed (XRing K) ∧ ringKrullDim (XRing K) = 2) ∧
    (IsDomain (K ⊗[Ground] QuotientRing) ∧ IsIntegrallyClosed (K ⊗[Ground] QuotientRing) ∧
      ringKrullDim (K ⊗[Ground] QuotientRing) = 3) := by
  obtain ⟨_,_,hd,hn,_,hs⟩ := theorem_7_1.surfaceFibres K (algebraMap Ground K)
  obtain ⟨hdom,hcl⟩ := Arithmetic.quotient_base_normal K
  exact ⟨⟨hs.normalization.domain,hn,hd⟩,hdom,hcl,theorem_7_1.cone.2.2 K⟩

/-! ## Crossing the arithmetic, divisorial and analytic descriptions -/
open Divisorial

/-- An arithmetic description of the non-klt locus on the complex threefold.
Quantification is over all proper smooth birational models, with no dimension
or nonvanishing assumption on their Jacobians. -/
theorem cone_powers_iff_non_klt (x : Sp D) :
    x ∈ closure (Set.range fun n => (cx (PeriodJoint.power n)).val.support) ↔
    ¬ ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [IsProper p] [Smooth (p ≫ πX)]
      (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W),
      Order.coheight z = 1 → p z ⤳ x → 0 < logDiscrepancy p (Singularity.model_threefold p hb) z := by
  rw [cone_powers_closure, ← Singularity.regular_iff_klt, Singularity.regular_local_iff]
  exact not_not.symm

/-- For *every* period value the resolved cone fibre is finite precisely when
all original points over it satisfy the strict discrepancy inequalities. -/
theorem resolved_finite_iff_klt (q : PolarizedOrbit.SiegelTarget 3) :
    {y : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down y) = q}.Finite ↔
    ∀ x : ComplexFibre.XAn, PeriodJoint.siegel x = q →
      ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [IsProper p] [Smooth (p ≫ πX)]
        (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W),
        Order.coheight z = 1 → p z ⤳ x.val.support →
          0 < logDiscrepancy p (Singularity.model_threefold p hb) z := by
  simp only [PeriodJoint.resolved_finite_iff, ← Singularity.regular_iff_klt,
    Singularity.regular_local_iff]
  rfl

/-- An uncountable resolved period fibre is detected by a point of the original
fibre in the arithmetic closure. The witness is a prime of the actual resolution,
with discrepancy -1 and order -2 of the pulled-back reflexive generator. -/
theorem resolved_uncountable_iff_order (q : PolarizedOrbit.SiegelTarget 3) :
    (¬ {y : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down y) = q}.Countable) ↔
    ∃ x : ComplexFibre.XAn, PeriodJoint.siegel x = q ∧
      x.val.support ∈ closure (Set.range fun n => (cx (PeriodJoint.power n)).val.support) ∧
      ∃ z : Index.Y, Order.coheight z = 1 ∧ Index.f z ⤳ x.val.support ∧
        Order.coheight (Index.f z) = 2 ∧ logDiscrepancy Index.f Index.smooth z - 1 = -1 ∧
        ∀ (K : Type) [Field K] [Algebra (Index.Y.Os z) K] [IsFractionRing (Index.Y.Os z) K]
          (hz : Order.coheight z = 1),
          stalkOrder Index.f Index.smooth z hz
            (CanonicalPullback.localPull Index.f Index.smooth z K
              (CanonicalPullback.atCentre (Index.f z) CanonicalClass.generator)) =
            WithZero.exp (-2 : ℤ) := by
  rw [PeriodJoint.resolved_uncountable_iff, cone_powers_closure]
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨z,hz,hs,hc,_,ha,_,_,ho⟩ :=
      (ArithmeticCanonical.theorem_7_1_geometric_singularity_profile x.val.support).2
        (fun hr => (Singularity.regular_local_iff _).mp hr hv)
    exact ⟨x,hx,hv,z,hz,hs,hc,ha,ho⟩
  · rintro ⟨x,hx,_,z,hz,hs,_,ha,_⟩
    have he : logDiscrepancy Index.f Index.smooth z = 0 := by linarith
    exact ⟨x,hx,hs.mem_closed Glue.vertexIdealX.support.isClosed
      (zero_centre_of_birational Index.f Index.smooth Glue.birational_blowdown z hz he).1⟩

/-! ## The conductor on the complex fibre, not just its arithmetic projection -/

private theorem dense_curve {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{0}} (i : Sp R ⟶ X) [IsClosedImmersion i] (d : ringKrullDim R = 1)
    (p : ℕ → X) (hi : Function.Injective p) (hp : ∀ n, p n ∈ Set.range i) :
    closure (Set.range p) = Set.range i := by
  have hsub := Set.range_subset_iff.mpr hp
  choose q hq using hp
  have hqi : Function.Injective q := by
    intro m n e
    exact hi ((hq m).symm.trans ((congrArg i e).trans (hq n)))
  have hd : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [d])
  let g : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  have hg : g ∈ closure (Set.range q) := by
    apply generic_mem_closure _ (Set.infinite_range_of_injective hqi)
    intro x _ hx
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd x.asIdeal
        (fun e => hx (PrimeSpectrum.ext e)) x.isPrime)
  refine Set.Subset.antisymm (closure_minimal hsub
    i.isClosedEmbedding.isClosed_range) ?_
  rintro _ ⟨x,rfl⟩
  apply closure_mono (show i '' Set.range q ⊆ Set.range p from by
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩; exact ⟨n,(hq n).symm⟩)
  apply image_closure_subset_closure_image i.continuous
  refine ⟨x,?_,rfl⟩
  exact (show g ⤳ x from specializes_iff_mem_closure.mpr (by
    rw [PrimeSpectrum.closure_singleton]; exact (bot_le : (⊥ : Ideal R) ≤ x.asIdeal))).mem_closed
      isClosed_closure hg

private theorem base_dim : ringKrullDim (Base ℂ) = 1 := by
  let e : Base ℂ ≃ₐ[Polynomial ℂ] LaurentPolynomial ℂ :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial ℂ)) _ _
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, laurent_krullDim,
    ringKrullDim_eq_zero_of_field, zero_add]

private lemma normal_of_open {X Y : Scheme.{0}} (i : Y ⟶ X) [IsOpenImmersion i]
    (a : X ⟶ Sp ℂ) [Smooth (i ≫ a)] (z : Y) : IsIntegrallyClosed (X.Os (i z)) := by
  have := normal_of_smooth (i ≫ a) z
  let e := RingEquiv.ofBijective (i.mapOs z) (i.bijective_mapOs z)
  exact IsIntegrallyClosed.of_equiv e.symm

/-- The nonnormal locus is exactly the nonsmooth locus; the converse uses
smoothness of the actual resolution on the isomorphism open. -/
theorem surface_smooth_iff_normal (x : XSpec ℂ) :
    (pX ℂ).SmoothAt x ↔ IsIntegrallyClosed ((XSpec ℂ).Os x) := by
  constructor
  · intro hs
    obtain ⟨U,hx,hsm⟩ := hs.nhds
    let z : U := ⟨x,hx⟩
    exact normal_of_open U.ι (pX ℂ) z
  · intro hn
    have h := resolution ℂ (by norm_num)
    have := h.smoothOpen
    have := SmoothOfRelativeDimension.smooth 2 ((isoOpen ℂ).ι ≫ pX ℂ)
    let z : isoOpen ℂ := ⟨x,(h.normalLocus x).mp hn⟩
    exact ((Scheme.Hom.smoothAt ((isoOpen ℂ).ι ≫ pX ℂ) z)).of_open

private theorem surface_range : Set.range (curveInclusion ℂ (by norm_num)) =
    {x : XSpec ℂ | ¬ (pX ℂ).SmoothAt x} := by
  rw [curve_range]
  ext x
  exact not_congr (((resolution ℂ (by norm_num)).normalLocus x).symm.trans
    (surface_smooth_iff_normal x).symm)

/-- Here the closure is taken *after* extension to C. -/
theorem surface_powers_closure :
    closure (Set.range fun n => (sx (PeriodJoint.power n)).val.support) =
      {x : XSpec ℂ | ¬ (pX ℂ).SmoothAt x} := by
  have h6 : IsUnit (6 : ℂ) := by norm_num
  have := Resolution.curve_closed ℂ h6
  have : IsDomain (Base ℂ) := Localization.Away.isDomain (Polynomial.X_ne_zero (R := ℂ))
  rw [← surface_range]
  apply dense_curve (curveInclusion ℂ h6) base_dim
  · intro m n he
    apply Joint.sample_injective
    exact Subtype.ext (Scheme.pt.rational_ext (pX ℂ) (Joint.sample m).property
      (Joint.sample n).property he)
  · intro n
    rw [surface_range]
    exact fun hs => Joint.sample_nonnormal n ((surface_smooth_iff_normal _).mp hs)

theorem surface_singular_dim :
    topologicalKrullDim {x : XSpec ℂ | ¬ (pX ℂ).SmoothAt x} = 1 := by
  have h6 : IsUnit (6 : ℂ) := by norm_num
  have := Resolution.curve_closed ℂ h6
  rw [← surface_range]
  exact curve_dim (curveInclusion ℂ h6) base_dim

/-! ## What the actual period values distinguish -/

private lemma branchJ_injective_above_one {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (he : branchJ x = branchJ y) : x = y := by
  let g : ℝ → ℝ := fun t => (t - 1) * (1 - t⁻¹)^2
  have hm : StrictMonoOn g (Set.Ioi 1) := by
    intro a ha b _ hab
    change 1 < a at ha
    have h0 : 0 < a := by linarith
    have h1 : 0 < 1 - a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
    have h2 := inv_anti₀ h0 hab.le
    dsimp [g]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sub_lt_sub_right hab 1)
      (pow_le_pow_left₀ h1.le (sub_le_sub_left h2 1) 2) (by linarith) (pow_pos (h1.trans_le (sub_le_sub_left h2 1)) 2)
  have conv (a : ℝ) (ha : 1 < a) : branchJ a = ((-256 * g a : ℝ) : ℂ) := by
    have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
    unfold branchJ g
    push_cast
    field_simp
    ring
  rw [conv x hx, conv y hy] at he
  exact hm.injOn hx hy (mul_left_cancel₀ (by norm_num : (-256 : ℝ) ≠ 0)
    (Complex.ofReal_injective he))

/-- Each sequence of period values is itself injective, strengthening infinitude
of the paired range. The test uses the full Siegel orbits, not marked periods. -/
theorem powers_period_injective :
    Function.Injective (fun n => Joint.siegel (sx (PeriodJoint.power n))) ∧
    Function.Injective (fun n => PeriodJoint.siegel (cx (PeriodJoint.power n))) := by
  have hi : Function.Injective (fun n => Joint.siegel (sx (PeriodJoint.power n))) := by
    intro m n e
    have he := (surface_value_iff (PeriodJoint.power m) (PeriodJoint.power n)).mp e
    rw [PeriodJoint.sample_value, PeriodJoint.sample_value] at he
    have hp (k : ℕ) : 1 < (2 : ℝ)^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
    have h := branchJ_injective_above_one (hp m) (hp n) (by push_cast; exact he)
    exact Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h)
  exact ⟨hi,fun m n e => hi ((same_period_fibres (PeriodJoint.power m) (PeriodJoint.power n)).mpr e)⟩

/-- In contrast, local liftability does not descend to a predicate of the
period value. The units -2 and 1/4 have the same invariant 1728. -/
theorem same_value_opposite_lifts :
    ∃ u : Groundˣ, PeriodJoint.value u = -2 ∧
      Joint.siegel (sx u) = Joint.siegel (sx PeriodJoint.quarterUnit) ∧
      PeriodJoint.siegel (cx u) = PeriodJoint.siegel (cx PeriodJoint.quarterUnit) ∧
      Horizontal Joint.siegel (sx u) ∧ Horizontal PeriodJoint.siegel (cx u) ∧
      ¬ Lift Joint.siegel (sx PeriodJoint.quarterUnit) ∧
      ¬ Lift PeriodJoint.siegel (cx PeriodJoint.quarterUnit) := by
  let u : Groundˣ := -two_unit.unit
  have hv : PeriodJoint.value u = -2 := by
    change algebraMap ℚ ℂ (algebraMap sixthRing ℚ (-2)) = _
    rw [map_neg, map_ofNat, map_neg, map_ofNat]
  have he : Joint.siegel (sx u) = Joint.siegel (sx PeriodJoint.quarterUnit) := by
    rw [surface_value_iff, hv, PeriodJoint.quarter_value]
    norm_num [branchJ]
  have hn : PeriodJoint.value u ≠ 1/4 := by rw [hv]; norm_num
  refine ⟨u,hv,he,(same_period_fibres _ _).mp he,(common_lift u).1.mpr hn,
    (common_lift u).2.mpr hn,?_,?_⟩
  · exact theorem_7_1.surfacePeriod.obstructed
  · exact theorem_7_1.conePeriod.obstructed

/-- The arithmetic examples with the full smooth-model lc inequality. Every
prime computing equality, on any such model, has closed centre exactly the
closure of the chosen integral sequence on the complex threefold. -/
theorem theorem_7_1_joint :
    Examples ∧ IsDomain QuotientRing ∧ IsIntegrallyClosed QuotientRing ∧
    ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [Smooth (p ≫ πX)]
      (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W), Order.coheight z = 1 →
      0 ≤ logDiscrepancy p (Singularity.model_threefold p hb) z ∧
      (logDiscrepancy p (Singularity.model_threefold p hb) z = 0 →
        closure ({p z} : Set (Sp D)) =
          closure (Set.range fun n => (cx (PeriodJoint.power n)).val.support)) := by
  obtain ⟨hex,hd,hn⟩ := theorem_7_1_arithmetic
  refine ⟨hex,hd,hn,?_⟩
  intro W p _ hb z hz
  refine ⟨(ArithmeticCanonical.theorem_7_1_geometric_singularity_profile (p z)).1 p hb z hz,?_⟩
  intro ha
  rw [Exceptional.zero_centre_eq p hb z hz ha, cone_powers_closure]
  ext x
  rw [← specializes_iff_mem_closure, Exceptional.centre_iff, Singularity.regular_local_iff]
  exact not_not

#print axioms theorem_7_1_joint
#print axioms arithmetic_flat_presented
#print axioms arithmetic_field_fibres
#print axioms surface_powers_closure
#print axioms surface_singular_dim
#print axioms cone_singular_dim
#print axioms cone_powers_iff_non_klt
#print axioms resolved_finite_iff_klt
#print axioms resolved_uncountable_iff_order
#print axioms powers_period_injective
#print axioms same_value_opposite_lifts

end Q478.TheoremSeven
