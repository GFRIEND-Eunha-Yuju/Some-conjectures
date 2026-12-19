import SevenNormalModel

/-! # §7.1 — the complex threefold, its double cover and its lc centre

The arithmetic vertex is pulled back as a closed *subscheme*. Centres are
scheme-theoretic images of residue field points. In particular, a closed point
on the curve is non-klt but is not itself the centre of a discrepancy -1 prime.
All the discrepancies below concern the complex fibre, not the integral model.
-/
noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre (D)
open scoped TensorProduct
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

/-! ## The schematic vertex and the contraction of the generic point -/

def vertexBase : Sp (LaurentPolynomial ℂ) ⟶ Sp Laurent :=
  Sp.map (laurentChange ℂ).toAlgHom.toRingHom ≫
    Sp.map (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ) (B := Laurent)).toRingHom

/-- The multiplicative group on the complex fibre is the actual pullback of
`vertex`, including its scheme structure. -/
theorem vertex_cartesian : IsPullback ComplexFibre.vertexInclusion vertexBase base vertex := by
  let e := Sp.map (laurentChange ℂ).toAlgHom.toRingHom
  have : IsIso e := by
    refine ⟨Sp.map (laurentChange ℂ).symm.toAlgHom.toRingHom, ?_, ?_⟩
    · rw [← Sp.map_comp, ← Sp.map_id]
      exact congrArg Sp.map (RingHom.ext (laurentChange ℂ).apply_symm_apply)
    · rw [← Sp.map_comp, ← Sp.map_id]
      exact congrArg Sp.map (RingHom.ext (laurentChange ℂ).symm_apply_apply)
  have sq : IsPullback e vertexBase
      (Sp.map (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
        (B := Laurent)).toRingHom) (𝟙 _) := .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have outer : IsPullback (ComplexFibre.vertexInclusion ≫ πX) vertexBase
      (Spec.algebraMap sixthRing ℂ) (vertex ≫ Spec.algebraMap sixthRing QuotientRing) := by
    rw [vertex_over]
    have h := sq.paste_horiz (Sp.pb_tensor sixthRing ℂ Laurent)
    rw [Category.id_comp] at h
    have he : e ≫ Sp.map (algebraMap ℂ (ℂ ⊗[sixthRing] Laurent)) =
        Sp.map (algebraMap ℂ (LaurentPolynomial ℂ)) := by
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext (laurentChange ℂ).commutes)
    rw [he] at h
    exact ComplexFibre.vertex_over.symm ▸ h
  apply outer.of_right _ PeriodJoint.complex_pullback
  unfold ComplexFibre.vertexInclusion vertexBase vertex base
  rw [← Sp.map_comp, ← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun _ => rfl)

/-- No radical is needed: the ideal used for the resolution already cuts
out the complex torus, without an embedded thickening. -/
theorem vertex_kernel : ComplexFibre.vertexInclusion.ker = Glue.vertexIdealX := by
  have : IsClosedImmersion vertex := vertex_closedImmersion
  rw [← vertex_cartesian.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, vertex, Sp.ker_map]
  rfl

theorem centre_generic_vertex : IsGenericPoint (Index.f Exceptional.η)
    (Set.range ComplexFibre.vertexInclusion) := by
  change closure ({Index.f Exceptional.η} : Set (Sp D)) = _
  rw [cone_vertex_range]
  ext x
  rw [← specializes_iff_mem_closure, Exceptional.centre_iff, Singularity.regular_local_iff]
  exact not_not

/-- The prime of the contracted generic point is the kernel of restriction
of functions to `ℂ[s,s⁻¹]`. -/
theorem centre_vertex_prime : (Index.f Exceptional.η).asIdeal =
    RingHom.ker (fibreVertexMap ℂ).toRingHom := by
  let t : Sp (LaurentPolynomial ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  apply le_antisymm
  · have hs := centre_generic_vertex.specializes (Set.mem_range_self t)
    have h := hs.mem_closed (Sp.ideal (Index.f Exceptional.η).asIdeal).support.isClosed
      ((Sp.mem_support_ideal _ _).mpr le_rfl)
    have he := (Sp.mem_support_ideal _ _).mp h
    exact fun _ ha => he ha
  · have h := centre_generic_vertex.mem
    rw [cone_vertex_range, ← vertex_kernel, ComplexFibre.vertexInclusion, Sp.ker_map] at h
    exact (Sp.mem_support_ideal _ _).mp h

/-- Scheme-theoretic image of the residue field of a model point. -/
theorem centre_kernel {W : Scheme.{0}} (p : W ⟶ Sp D) (z : W) :
    ((W.ptRes z).hom ≫ p).ker = Sp.ideal (p z).asIdeal := by
  let a := p.pt (W.ptRes z)
  have ha : a.support = p z := by rw [show a = _ from rfl, Scheme.pt.support_pt, Scheme.pt.support_ptRes]
  change a.hom.ker = _
  rw [← ha, Sp.support_asIdeal_field, ← Sp.ker_map, ← Sp.hom_pt, Sp.pt_toRingHom]

/-- Schematic image, not just the closure of a set of complex points. -/
theorem centre_kernel_iff {W : Scheme.{0}} (p : W ⟶ Sp D) (z : W) :
    ((W.ptRes z).hom ≫ p).ker = Glue.vertexIdealX ↔ p z = Index.f Exceptional.η := by
  rw [centre_kernel, ← vertex_kernel, ComplexFibre.vertexInclusion, Sp.ker_map,
    ← centre_vertex_prime, Sp.ideal_injective.eq_iff]
  exact ⟨PrimeSpectrum.ext, fun h => congrArg PrimeSpectrum.asIdeal h⟩

/-! ## The unresolved double cover, before any blowup (paper, lines 758–760, 770–771) -/

private theorem vertex_quarter (t : Sp (LaurentPolynomial ℂ))
    (ht : 1 - 4 * fibreParameter ℂ ∈ t.asIdeal) :
    t = (ComplexFibre.vertexParam (1/4)).val.support := by
  let ev := (ComplexFibre.vertexParam (1/4)).val.toRingHom
  let q := ((Sp (LaurentPolynomial ℂ)).ptRes t).toRingHom
  let k := q.comp (algebraMap ℂ (LaurentPolynomial ℂ))
  have hker : RingHom.ker q = t.asIdeal := Sp.ker_ptRes t
  have hconst (c : ℂ) : ev (LaurentPolynomial.C c) = c := by
    have h := (ComplexFibre.vertexParam (1/4)).property
    change (Sp.map (algebraMap ℂ (LaurentPolynomial ℂ))).pt _ = Sp.pt (RingHom.id ℂ) at h
    rw [Sp.map_pt] at h
    exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective h) c
  have hs : q (fibreParameter ℂ) = k (1/4) := by
    have hq : q (1 - 4 * fibreParameter ℂ) = 0 := by
      rw [← hker] at ht
      exact ht
    rw [map_sub, map_one, map_mul, map_ofNat, sub_eq_zero] at hq
    have hk := ((isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℂ) ≠ 0)).map k).ne_zero
    rw [map_ofNat] at hk
    apply mul_left_cancel₀ hk
    rw [← hq, ← map_ofNat k 4, ← map_mul]
    norm_num
  have he : q = k.comp ev := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    apply Polynomial.ringHom_ext
    · intro c
      change q (Polynomial.toLaurent (Polynomial.C c)) = k (ev (Polynomial.toLaurent (Polynomial.C c)))
      rw [Polynomial.toLaurent_C, hconst]; rfl
    · change q (Polynomial.toLaurent Polynomial.X) = k (ev (Polynomial.toLaurent Polynomial.X))
      rw [Polynomial.toLaurent_X, hs]
      exact congrArg k (ComplexFibre.vertexParam_s (by norm_num : (1/4 : ℂ) ≠ 0)).symm
  apply PrimeSpectrum.ext
  rw [Sp.support_asIdeal_field]
  ext a
  change a ∈ t.asIdeal ↔ ev a = 0
  rw [← hker, RingHom.mem_ker]
  rw [he, RingHom.comp_apply, map_eq_zero_iff k k.injective]

/-- All scheme points except the single specified complex point belong to
one of the three finite étale charts of the invariant ring. -/
theorem quotient_chart_of_ne_branch (x : Sp D) (hne : x ≠ ComplexFibre.branchPoint.val.support) :
    ∃ i, base x ∈ PrimeSpectrum.basicOpen (signSquare i) := by
  apply (quotient_principal_cover (base x)).mpr
  by_cases ho : x ∈ Index.punctured
  · exact Or.inr ((Index.Depth.open_iff x).mp ho).symm
  · left
    intro h
    have hv : x ∈ Set.range ComplexFibre.vertexInclusion := by
      rw [cone_vertex_range]
      exact not_not.mp ho
    obtain ⟨t,rfl⟩ := hv
    have ht : 1 - 4 * fibreParameter ℂ ∈ t.asIdeal := by
      let r := (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
        (B := QuotientRing)).toRingHom
      change fibreVertexMap ℂ (r (1 - 4 * sCoord)) ∈ t.asIdeal at h
      rw [map_sub, map_one, map_mul, map_ofNat, map_sub, map_one, map_mul, map_ofNat] at h
      change 1 - 4 * fibreVertexMap ℂ (1 ⊗ₜ[sixthRing] sCoord) ∈ t.asIdeal at h
      rwa [fibreVertexMap_s] at h
    exact hne (congrArg ComplexFibre.vertexInclusion (vertex_quarter t ht))

private theorem etale_on_principal {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (r : B) (h : Algebra.Etale A (Localization.Away r)) (x : Sp B) (hx : r ∉ x.asIdeal) :
    (Sp.map (algebraMap A B)).EtaleAt x := by
  let i := Sp.map (algebraMap B (Localization.Away r))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization r
  have hi : Etale (i ≫ Sp.map (algebraMap A B)) := by
    unfold i
    rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
    exact (HasRingHomProperty.Spec_iff (P := @Etale) (Q := @RingHom.Etale)).mpr
      (RingHom.etale_algebraMap.mpr h)
  have hr : x ∈ Set.range i := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r)))
    rw [PrimeSpectrum.localization_away_comap_range _ r]
    exact hx
  obtain ⟨y,rfl⟩ := hr
  exact ((i ≫ Sp.map (algebraMap A B)).etaleAt y).of_open

/-- The map in this statement is the base change of the original finite
quotient, not the étale cover of the resolved charts. -/
theorem quotient_etale_except_quarter {T : Scheme.{0}} {u : T ⟶ Sp (Cover parameter)}
    {q : T ⟶ Sp D} (sq : IsPullback u q quotientProjection base) (y : T)
    (hne : q y ≠ ComplexFibre.branchPoint.val.support) : q.EtaleAt y := by
  obtain ⟨i, hi⟩ := quotient_chart_of_ne_branch (q y) hne
  have e : base (q y) = quotientProjection (u y) :=
    congrArg (fun g : T ⟶ Sp QuotientRing => g y) sq.w.symm
  rw [e] at hi
  apply Scheme.Hom.EtaleAt.baseChange sq
  exact etale_on_principal (A := QuotientRing) (B := Cover parameter)
    (algebraMap _ _ (signSquare i)) (DoubleCover.etale_localization _ _ (quotient_principal i)) _ hi

/-! ## The lc centre and the non-klt locus on the complex quotient -/

/-- A divisorial lc centre, with its ideal sheaf, computed on any proper
normal birational model. Neither the centre nor the model is prescribed. -/
def IsNormalLCCentre (I : (Sp D).IdealSheafData) : Prop :=
  ∃ (W : Scheme.{0}) (p : W ⟶ Sp D) (_ : IsProper p)
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : Positive.nnNormal W)
    (z : W) (hz : Order.coheight z = 1),
    normalLogDiscrepancy p hb hn z hz = 0 ∧ ((W.ptRes z).hom ≫ p).ker = I

/-- Failure of the strict log discrepancy test at a scheme point. The
centre is allowed to contain `x`, not required to equal the singleton. -/
def normalNonKlt : Set (Sp D) :=
  {x | ¬ ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [IsProper p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : Positive.nnNormal W)
    (z : W) (hz : Order.coheight z = 1), p z ⤳ x → 0 < normalLogDiscrepancy p hb hn z hz}

/-- Even for models not assumed proper, a centre different from the
schematic vertex forces log discrepancy at least `1/2`, by integrality
of the bicanonical order. -/
theorem normal_centre_gap {W : Scheme.{0}} (p : W ⟶ Sp D) [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : Positive.nnNormal W)
    (z : W) (hz : Order.coheight z = 1) :
    0 ≤ normalLogDiscrepancy p hb hn z hz ∧
    (normalLogDiscrepancy p hb hn z hz = 0 → ((W.ptRes z).hom ≫ p).ker = Glue.vertexIdealX) ∧
    (((W.ptRes z).hom ≫ p).ker ≠ Glue.vertexIdealX → 1/2 ≤ normalLogDiscrepancy p hb hn z hz) := by
  obtain ⟨hl,_,hc⟩ := normal_log_canonical p hb hn z hz
  have h := fun ha => (centre_kernel_iff p z).mpr (hc ha)
  refine ⟨hl,h,fun he => ?_⟩
  have hp := lt_of_le_of_ne hl (fun heq => he (h heq.symm))
  unfold normalLogDiscrepancy at hp ⊢
  have hi : (-2 : ℤ) < normalSquareOrder p hb hn z hz := by
    exact_mod_cast (show (-2 : ℚ) < (normalSquareOrder p hb hn z hz : ℚ) by linarith)
  have hj : (-1 : ℚ) ≤ (normalSquareOrder p hb hn z hz : ℚ) := by
    exact_mod_cast (show (-1 : ℤ) ≤ normalSquareOrder p hb hn z hz by omega)
  linarith

local instance resolutionProperJoint : IsProper Index.f := Glue.proper_blowdown

/-- Uniqueness as a closed subscheme, not just up to equality of supports. -/
theorem normal_lc_centre_iff (I : (Sp D).IdealSheafData) :
    IsNormalLCCentre I ↔ I = Glue.vertexIdealX := by
  constructor
  · rintro ⟨W,p,_,hb,hn,z,hz,ha,rfl⟩
    exact (normal_centre_gap p hb hn z hz).2.1 ha
  · rintro rfl
    exact ⟨Index.Y,Index.f,inferInstance,Glue.birational_blowdown,resolution_nnNormal,
      Exceptional.η,Exceptional.coheight_eta,normal_exceptional_sharp.1,
      (centre_kernel_iff _ _).mpr rfl⟩

/-- Equality of the three loci on *all* points of the complex threefold. -/
theorem normal_non_klt_locus :
    normalNonKlt = {x : Sp D | ¬ IsRegularLocalRing ((Sp D).Os x)} ∧
    normalNonKlt = Set.range ComplexFibre.vertexInclusion ∧
    normalNonKlt = {x | ∃ I, IsNormalLCCentre I ∧ x ∈ I.support} ∧
    topologicalKrullDim normalNonKlt = 1 := by
  have hs : normalNonKlt = {x : Sp D | ¬ IsRegularLocalRing ((Sp D).Os x)} := by
    ext x
    exact not_congr (regular_iff_klt_normal x).symm
  have hv : normalNonKlt = Set.range ComplexFibre.vertexInclusion := by
    rw [hs,cone_vertex_range]
    ext x
    exact (not_congr (Singularity.regular_local_iff x)).trans not_not
  refine ⟨hs,hv,?_,hs.symm ▸ cone_singular_dim⟩
  rw [hv,cone_vertex_range]
  ext x
  simp only [Set.mem_ofPred_eq,normal_lc_centre_iff,exists_eq_left]
  rfl

open private height_bound strict_height from ArithmeticExceptional

/-- The branch point has codimension three, lies in the non-klt locus,
and is a strict specialization of the generic point of its unique lc centre. -/
theorem quarter_singularity :
    ComplexFibre.branchPoint.val.support ∈ normalNonKlt ∧
    Order.coheight ComplexFibre.branchPoint.val.support = 3 ∧
    Index.f Exceptional.η ⤳ ComplexFibre.branchPoint.val.support ∧
    ComplexFibre.branchPoint.val.support ≠ Index.f Exceptional.η := by
  obtain ⟨hs,hn⟩ := Exceptional.unit_specialization PeriodJoint.quarterUnit
  rw [(cone_branch_iff _).mpr PeriodJoint.quarter_value] at hs hn
  have hc := strict_height hs hn
  rw [Exceptional.centre_codimension] at hc
  norm_num at hc
  refine ⟨?_,le_antisymm (height_bound _) hc,hs,hn⟩
  rw [normal_non_klt_locus.1]
  exact (Exceptional.centre_iff _).mp hs

/-- No closed point, not even the obstruction at `s = 1/4`, is itself
an lc centre. -/
theorem closed_point_not_lc_centre (x : Sp D) (hx : IsClosed ({x} : Set (Sp D))) :
    ¬ IsNormalLCCentre (Sp.ideal x.asIdeal) := by
  intro h
  have he : x = Index.f Exceptional.η := by
    have hi := (normal_lc_centre_iff _).mp h
    rw [← vertex_kernel,ComplexFibre.vertexInclusion,Sp.ker_map,← centre_vertex_prime] at hi
    exact PrimeSpectrum.ext (Sp.ideal_injective hi)
  subst x
  exact quarter_singularity.2.2.2 (quarter_singularity.2.2.1.mem_closed hx rfl)

/-- The original quotient is étale over every point of codimension at most two. -/
theorem quotient_etale_low_codimension {T : Scheme.{0}} {u : T ⟶ Sp (Cover parameter)}
    {q : T ⟶ Sp D} (sq : IsPullback u q quotientProjection base) (y : T)
    (hy : Order.coheight (q y) ≤ 2) : q.EtaleAt y := by
  apply quotient_etale_except_quarter sq y
  intro h
  rw [h,quarter_singularity.2.1] at hy
  norm_num at hy

/-! ## Codimension on the source of the original quotient -/

abbrev ComplexCoverRing := Cover (fibreParameter ℂ)

def complexCoverBase : Sp ComplexCoverRing ⟶ Sp (Cover parameter) :=
  Sp.map (A := ℂ ⊗[sixthRing] Cover parameter) (B := ComplexCoverRing)
    (coverFibreEquiv ℂ).toAlgHom.toRingHom ≫
    Sp.map (A := Cover parameter) (B := ℂ ⊗[sixthRing] Cover parameter)
      (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
      (B := Cover parameter)).toRingHom

def complexQuotient : Sp ComplexCoverRing ⟶ Sp D :=
  Sp.map ((invariantRing (fibreParameter ℂ)).val.toRingHom.comp
    (quotientFibreEquiv ℂ).toAlgHom.toRingHom)

/-- This is the original invariant inclusion after scalar extension. -/
theorem complexQuotient_cartesian :
    IsPullback complexCoverBase complexQuotient quotientProjection base := by
  let e := Sp.map (A := ℂ ⊗[sixthRing] Cover parameter) (B := ComplexCoverRing)
    (coverFibreEquiv ℂ).toAlgHom.toRingHom
  have : IsIso e := by
    refine ⟨Sp.map (A := ComplexCoverRing) (B := ℂ ⊗[sixthRing] Cover parameter)
      (coverFibreEquiv ℂ).symm.toAlgHom.toRingHom, ?_, ?_⟩
    · rw [← Sp.map_comp, ← Sp.map_id]
      exact congrArg Sp.map (RingHom.ext (coverFibreEquiv ℂ).apply_symm_apply)
    · rw [← Sp.map_comp, ← Sp.map_id]
      exact congrArg Sp.map (RingHom.ext (coverFibreEquiv ℂ).symm_apply_apply)
  have sq : IsPullback e complexCoverBase
      (Sp.map (A := Cover parameter) (B := ℂ ⊗[sixthRing] Cover parameter)
      (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
        (B := Cover parameter)).toRingHom) (𝟙 _) := .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have outer : IsPullback (complexQuotient ≫ πX) complexCoverBase
      (Spec.algebraMap sixthRing ℂ) (quotientProjection ≫ Spec.algebraMap sixthRing QuotientRing) := by
    have ho : quotientProjection ≫ Spec.algebraMap sixthRing QuotientRing =
        Spec.algebraMap sixthRing (Cover parameter) := by
      change Sp.map (algebraMap QuotientRing (Cover parameter)) ≫ Sp.map _ = Sp.map _
      rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
    rw [ho]
    have h := sq.paste_horiz (Sp.pb_tensor sixthRing ℂ (Cover parameter))
    rw [Category.id_comp] at h
    have he : e ≫ Sp.map (algebraMap ℂ (ℂ ⊗[sixthRing] Cover parameter)) =
        complexQuotient ≫ πX := by
      rw [complexQuotient,πX,← Sp.map_comp,← Sp.map_comp]
      refine congrArg Sp.map (RingHom.ext fun c => ?_)
      exact (coverFibreEquiv ℂ).commutes c |>.trans
        (congrArg Subtype.val ((quotientFibreEquiv ℂ).commutes c)).symm
    rwa [he] at h
  apply IsPullback.flip
  apply outer.of_right _ PeriodJoint.complex_pullback
  rw [complexQuotient,base,complexCoverBase,show quotientProjection =
    Sp.map (algebraMap QuotientRing (Cover parameter)) from rfl,
    ← Sp.map_comp, ← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun _ => rfl)

theorem complexQuotient_finite : IsFinite complexQuotient :=
  MorphismProperty.of_isPullback (P := @IsFinite) complexQuotient_cartesian quotientProjection_finite

open private ft_X from ConeBirational

/-- Points lying over the exceptional branch value are closed in the
integral three-dimensional source, hence have codimension three there too. -/
theorem complexQuotient_branch_codimension (y : Sp ComplexCoverRing)
    (h : complexQuotient y = ComplexFibre.branchPoint.val.support) : Order.coheight y = 3 := by
  have := complexQuotient_finite
  have := ft_X
  have := (Arithmetic.cover_base_normal ℂ).1
  have : IsIntegral (Sp ComplexCoverRing) :=
    (affine_isIntegral_iff (CommRingCat.of ComplexCoverRing)).mpr inferInstance
  have hm : IsMin (complexQuotient y) := by
    rw [h]
    have hv := quarter_singularity.1
    rw [normal_non_klt_locus.2.1,cone_vertex_range] at hv
    have hc := Exceptional.closed_of_strict _ hv quarter_singularity.2.2.2
    intro z hz
    have he : z = ComplexFibre.branchPoint.val.support :=
      (Scheme.le_iff_specializes.mp hz).mem_closed hc rfl
    exact he.ge
  have hz := Order.height_eq_zero.mpr (complexQuotient.strictMono_of_locallyQuasiFinite.isMin_of_apply hm)
  have hd := (complexQuotient ≫ πX).height_add_coheight y
  rw [hz,zero_add] at hd
  have he : ringKrullDim ComplexCoverRing = 3 := by
    change ringKrullDim (Cover (fibreParameter ℂ)) = 3
    have hh := complex_fibre_dim
    rw [ringKrullDim_eq_of_ringEquiv (quotientFibreEquiv ℂ).toRingEquiv, invariantRing_dim] at hh
    exact hh
  change (Order.coheight y : WithBot ℕ∞) = topologicalKrullDim (PrimeSpectrum ComplexCoverRing) at hd
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,he] at hd
  exact WithBot.coe_eq_coe.mp (by simpa using hd : (Order.coheight y : WithBot ℕ∞) = ↑(3 : ℕ∞))

/-- In particular the morphism of §7.1 is étale at all prime divisors,
with codimension measured upstairs. -/
theorem complexQuotient_etale (y : Sp ComplexCoverRing) (hy : Order.coheight y ≤ 2) :
    complexQuotient.EtaleAt y := by
  apply quotient_etale_except_quarter complexQuotient_cartesian y
  intro h
  rw [complexQuotient_branch_codimension y h] at hy
  norm_num at hy

/-! ## The fixed point and ramification before the resolution -/

/-- A deck transformation of an integral affine scheme fixing a residue
field point of the étale locus has to be the identity. Compare the two
maps out of the *local ring point*, then use injectivity into the stalk. -/
private theorem deck_identity {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (i : R →+* S) (σ : S →+* S) (hi : σ.comp i = i) (y : Sp S)
    (hf : ((Sp S).ptRes y).toRingHom.comp σ = ((Sp S).ptRes y).toRingHom)
    (he : (Sp.map i).EtaleAt y) : σ = RingHom.id S := by
  let a := (Sp S).ptOs y
  let b := Sp.pt (a.toRingHom.comp σ)
  have hab : a = b := by
    apply he.ext_local (p := (Sp S).res y) (Scheme.pt.support_ptOs _)
    · dsimp only [b,a]
      rw [Sp.pt_map,← RingHom.comp_assoc,← Sp.toRingHom_map,← Scheme.ptRes_def,hf,Sp.pt_toRingHom]
    · rw [Sp.map_pt,Sp.map_pt,show b = _ from rfl,Sp.toRingHom_pt,RingHom.comp_assoc,hi]
  have hi' : Function.Injective a.toRingHom := by
    have : y.asIdeal.IsPrime := y.isPrime
    intro u v huv
    apply IsLocalization.injective (Localization.AtPrime y.asIdeal) y.asIdeal.primeCompl_le_nonZeroDivisors
    rw [← Sp.osEquiv_ptOs,← Sp.osEquiv_ptOs,huv]
  have hah : a.toRingHom = a.toRingHom.comp σ :=
    (congrArg Scheme.pt.toRingHom hab).trans (Sp.toRingHom_pt _)
  exact RingHom.ext fun r => hi' (DFunLike.congr_fun hah.symm r)

private theorem quarter_vanishing (i : AntiCoord) :
    signSquare i ∈ (base ComplexFibre.branchPoint.val.support).asIdeal := by
  by_contra h
  have ho := (quotient_principal_cover (base ComplexFibre.branchPoint.val.support)).mp ⟨i,h⟩
  rcases ho with ht | hab
  · let r := (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
      (B := QuotientRing)).toRingHom
    apply ht
    change fibreVertexMap ℂ (r (1 - 4 * sCoord)) ∈ (ComplexFibre.vertexParam (1/4)).val.support.asIdeal
    rw [Sp.support_asIdeal_field,RingHom.mem_ker,map_sub r,map_one r,map_mul r,map_ofNat r,
      map_sub,map_one,map_mul,map_ofNat]
    change (ComplexFibre.vertexParam (1/4)).val.toRingHom
      (1 - 4 * fibreVertexMap ℂ (1 ⊗ₜ[sixthRing] sCoord)) = 0
    rw [fibreVertexMap_s,map_sub,map_one,map_mul,map_ofNat,
      ComplexFibre.vertexParam_s (by norm_num : (1/4 : ℂ) ≠ 0)]
    norm_num
  · have hv := quarter_singularity.1
    rw [normal_non_klt_locus.2.1,cone_vertex_range] at hv
    exact ((Index.Depth.open_iff _).mpr hab.symm) hv

private def coverChange : Cover parameter →+* ComplexCoverRing :=
  (coverFibreEquiv ℂ).toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ) (B := Cover parameter)).toRingHom

private theorem coverChange_coord (i : Coord) :
    coverChange (coord parameter i) = coord (fibreParameter ℂ) i := coverFibreEquiv_coord ℂ i

/-- The point over the quarter value is the vertex at `2t = 1`.
These are identities in its residue field, not choices of coordinates
on a lift of the resolution. -/
theorem complexQuotient_branch_coordinates (y : Sp ComplexCoverRing)
    (h : complexQuotient y = ComplexFibre.branchPoint.val.support) :
    let x := fun i => ((Sp ComplexCoverRing).ptRes y).toRingHom (coord (fibreParameter ℂ) i)
    2 * x .t = 1 ∧ x .a = 0 ∧ x .b = 0 ∧ x .c = 0 ∧ x .d = 0 := by
  let f := ((Sp ComplexCoverRing).ptRes y).toRingHom
  have hv (i : AntiCoord) : f (coverChange (anti i)) = 0 := by
    rw [← RingHom.mem_ker,show RingHom.ker f = y.asIdeal from Sp.ker_ptRes y]
    change anti i ∈ (complexCoverBase y).asIdeal
    apply (complexCoverBase y).isPrime.mem_of_pow_mem 2
    rw [anti_sq]
    change signSquare i ∈ (quotientProjection (complexCoverBase y)).asIdeal
    have e : quotientProjection (complexCoverBase y) = base (complexQuotient y) :=
      congrArg (fun g : Sp ComplexCoverRing ⟶ Sp QuotientRing => g y) complexQuotient_cartesian.w
    rw [e,h]; exact quarter_vanishing i
  have ht := hv .time
  have hc := hv .c
  have hd := hv .d
  simp only [anti,map_sub,map_mul,map_ofNat,map_one,coverChange_coord] at ht hc hd
  let x := fun i => f (coord (fibreParameter ℂ) i)
  have he := BaseChange.map_equations _ _ (coord_equations (fibreParameter ℂ)) f
  have h1 : x .a ^ 2 + x .b ^ 2 = 0 := he.2.1.symm.trans (by change f (coord _ .c) ^ 2 = 0; rw [hc, zero_pow (by decide)])
  have h2 : x .a ^ 2 + 2 * x .b ^ 2 = 0 := he.2.2.1.symm.trans (by change f (coord _ .d) ^ 2 = 0; rw [hd, zero_pow (by decide)])
  have hb : x .b ^ 2 = 0 := by linear_combination h2 - h1
  have ha : x .a ^ 2 = 0 := by linear_combination h1 - hb
  exact ⟨sub_eq_zero.mp ht,sq_eq_zero_iff.mp ha,sq_eq_zero_iff.mp hb,hc,hd⟩

/-- On the fibre over the branch value the three anti-invariant coordinates
vanish in every residue field, so the action fixes the field point itself. -/
theorem complexQuotient_fixed (y : Sp ComplexCoverRing)
    (h : complexQuotient y = ComplexFibre.branchPoint.val.support) :
    ((Sp ComplexCoverRing).ptRes y).toRingHom.comp (reflection (fibreParameter ℂ)).toRingHom =
      ((Sp ComplexCoverRing).ptRes y).toRingHom := by
  let f := ((Sp ComplexCoverRing).ptRes y).toRingHom
  obtain ⟨ht,_,_,hc,hd⟩ := complexQuotient_branch_coordinates y h
  change 2 * f (coord (fibreParameter ℂ) .t) = 1 at ht
  change f (coord (fibreParameter ℂ) .c) = 0 at hc
  change f (coord (fibreParameter ℂ) .d) = 0 at hd
  change f.comp _ = f
  apply BaseChange.hom_ext
  · intro r
    exact congrArg f ((reflection (fibreParameter ℂ)).commutes r)
  · intro i
    change f (reflection (fibreParameter ℂ) (coord (fibreParameter ℂ) i)) = _
    rw [reflection_coord]
    cases i <;> simp only [flipCoords,map_sub,map_one,map_neg,hc,hd,neg_zero]
    linear_combination -ht

private theorem not_etale_of_fixed (y : Sp ComplexCoverRing)
    (h : ((Sp ComplexCoverRing).ptRes y).toRingHom.comp (reflection (fibreParameter ℂ)).toRingHom =
      ((Sp ComplexCoverRing).ptRes y).toRingHom) : ¬ complexQuotient.EtaleAt y := by
  intro he
  have := (Arithmetic.cover_base_normal ℂ).1
  let i : D →+* ComplexCoverRing := (invariantRing (fibreParameter ℂ)).val.toRingHom.comp
    (quotientFibreEquiv ℂ).toAlgHom.toRingHom
  have hi : (reflection (fibreParameter ℂ)).toRingHom.comp i = i := by
    apply RingHom.ext
    intro a
    exact (quotientFibreEquiv ℂ a).property
  have hid : (reflection (fibreParameter ℂ)).toRingHom = RingHom.id ComplexCoverRing := by
    refine deck_identity (R := D) (S := ComplexCoverRing) i _ hi y h ?_
    exact he
  have hu : IsUnit (denom (0 : LaurentPolynomial ℂ) 0) := by
    simpa only [denom,map_mul,map_add,map_pow,map_zero,map_sub,map_ofNat,map_one] using
      vertex_denom_unit.map (BaseChange.coeff (laurentChange ℂ))
  exact reflection_ne_id (fibreParameter ℂ) hu (AlgHom.ext fun r => DFunLike.congr_fun hid r)

/-- The exceptional value is an actual branch value. -/
theorem complexQuotient_etale_iff (y : Sp ComplexCoverRing) :
    complexQuotient.EtaleAt y ↔ complexQuotient y ≠ ComplexFibre.branchPoint.val.support :=
  ⟨fun he h => not_etale_of_fixed y (complexQuotient_fixed y h) he,
    quotient_etale_except_quarter complexQuotient_cartesian y⟩

/-- Fixed means fixed as a residue-field-valued point, not merely as a
prime ideal (the generic prime, for example, is invariant as an ideal). -/
theorem complexQuotient_fixed_iff (y : Sp ComplexCoverRing) :
    ((Sp ComplexCoverRing).ptRes y).toRingHom.comp (reflection (fibreParameter ℂ)).toRingHom =
      ((Sp ComplexCoverRing).ptRes y).toRingHom ↔
    complexQuotient y = ComplexFibre.branchPoint.val.support := by
  exact ⟨fun hf => Classical.byContradiction fun h =>
    not_etale_of_fixed y hf ((complexQuotient_etale_iff y).mpr h), complexQuotient_fixed y⟩

/-- Norms `r * σ(r)` separate the fixed prime from all other primes. -/
private theorem branch_le (x y : Sp ComplexCoverRing)
    (hx : complexQuotient x = ComplexFibre.branchPoint.val.support)
    (hy : complexQuotient y = ComplexFibre.branchPoint.val.support) : x.asIdeal ≤ y.asIdeal := by
  intro r hr
  let σ := reflection (fibreParameter ℂ)
  have hs : σ (σ r) = r := DFunLike.congr_fun (reflection_sq (fibreParameter ℂ)) r
  let n : invariantRing (fibreParameter ℂ) := ⟨r * σ r,show σ (r * σ r) = r * σ r by
    rw [map_mul,hs,mul_comm]⟩
  have hn (z : Sp ComplexCoverRing) : (quotientFibreEquiv ℂ).symm n ∈ (complexQuotient z).asIdeal ↔
      r * σ r ∈ z.asIdeal := by
    change (quotientFibreEquiv ℂ ((quotientFibreEquiv ℂ).symm n)).val ∈ z.asIdeal ↔ _
    rw [AlgEquiv.apply_symm_apply]
  have h := (hn x).mpr (x.asIdeal.mul_mem_right _ hr)
  rw [hx,← hy,hn] at h
  rcases y.isPrime.mem_or_mem h with h | h
  · exact h
  · rw [← Sp.ker_ptRes,RingHom.mem_ker] at h ⊢
    exact (DFunLike.congr_fun (complexQuotient_fixed y hy) r).symm.trans h

theorem complexQuotient_surjective : Surjective complexQuotient :=
  MorphismProperty.of_isPullback (P := @Surjective) complexQuotient_cartesian quotientProjection_surjective

/-- There is exactly one ramification point of the unresolved quotient. -/
theorem complexQuotient_unique_ramification : ∃! y, ¬ complexQuotient.EtaleAt y := by
  obtain ⟨y,hy⟩ := complexQuotient_surjective.1 ComplexFibre.branchPoint.val.support
  refine ⟨y,not_etale_of_fixed y (complexQuotient_fixed y hy),fun x hx => ?_⟩
  change ¬ complexQuotient.EtaleAt x at hx
  rw [complexQuotient_etale_iff,not_not] at hx
  exact PrimeSpectrum.ext (le_antisymm (branch_le x y hx hy) (branch_le y x hy hx))

/-- The whole exceptional divisor, not only its generic point, contracts
scheme-theoretically to the same multiplicative group. -/
theorem exceptional_image_kernel :
    (Index.F.subschemeι ≫ Index.f).ker = ComplexFibre.vertexInclusion.ker := by
  rw [vertex_kernel]
  apply le_antisymm
  · have hm := Exceptional.generic_spec.mem
    rw [← Index.F.range_subschemeι] at hm
    obtain ⟨z,hz⟩ := hm
    have he := (centre_kernel_iff (Index.F.subschemeι ≫ Index.f) z).mpr
      (by rw [Scheme.Hom.comp_apply,hz])
    exact (Scheme.Hom.le_ker_comp _ _).trans he.le
  · rw [← Scheme.IdealSheafData.comap_eq_bot_iff,Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_eq_bot_iff,Scheme.IdealSheafData.ker_subschemeι]
    exact Glue.exc_eq_comap.ge

/-! ## The curves contracted on the same resolution (paper, line 783) -/

/-- Transcendence degrees in the tower `ℂ ⊆ κ(x) ⊆ κ(y)`. In particular
this computes heights *in the fibre*, also over nonclosed scheme points. -/
private lemma fibre_height (x : Sp D) (y : Index.f.fiber x) :
    Order.height (Index.f.fiberι x y) = Order.height x + Order.height y := by
  have := ft_X
  have := Index.smooth.smooth
  let p : Index.f.fiber x ⟶ Sp ((Sp D).residueField x) := Index.f.fiberToSpecResidueField x
  have : LocallyOfFiniteType p :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback Index.f ((Sp D).fromSpecResidueField x)) inferInstance
  let a := πX.pt ((Sp D).ptRes x)
  have he : Index.f.fiberι x ≫ Index.π = p ≫ Sp.map a.toRingHom := by
    rw [← Sp.hom_pt, Sp.pt_toRingHom]
    exact Index.f.fiber_fac_assoc x πX
  rw [Index.π.height_eq_resTrdeg, ← Scheme.Hom.resTrdeg_comp_of_isPreimmersion, he,
    πX.height_eq_trdeg, p.height_eq_trdeg, Scheme.Hom.resTrdeg, Scheme.pt.pt_comp,
    Sp.map_pt, Sp.toRingHom_pt, RingHom.trdegENat_comp_field]

private lemma heights_at_exceptional :
    Order.height Exceptional.η = 2 ∧ Order.height (Index.f Exceptional.η) = 1 := by
  have := ft_X
  have := Index.smooth.smooth
  have := Singularity.fibre_integral
  have := normal_model_integral Index.f Glue.birational_blowdown resolution_nnNormal
  have ha := Index.π.height_add_coheight Exceptional.η
  rw [← Index.π.rdim_eq_dim Exceptional.η, Index.smooth.rdim, Exceptional.coheight_eta] at ha
  have hb := πX.height_add_coheight (Index.f Exceptional.η)
  rw [topologicalKrullDim_sp,complex_fibre_dim,Exceptional.centre_codimension] at hb
  have ha' : Order.height Exceptional.η + 1 = 3 := WithBot.coe_eq_coe.mp (by simpa using ha)
  have hb' : Order.height (Index.f Exceptional.η) + 2 = 3 := WithBot.coe_eq_coe.mp (by simpa using hb)
  have cancel {a b n : ℕ∞} (hn : n ≠ ⊤) (he : a + n = b + n) : a = b :=
    le_antisymm ((ENat.add_le_add_iff_right hn).mp he.le) ((ENat.add_le_add_iff_right hn).mp he.ge)
  exact ⟨cancel (by simp : (1 : ℕ∞) ≠ ⊤) (ha'.trans (by norm_num)),
    cancel (by simp : (2 : ℕ∞) ≠ ⊤) (hb'.trans (by norm_num))⟩

/-- The analytic points contributing the infinite fibre of the blowdown give
pairwise distinct scheme points of its scheme-theoretic fibre. -/
theorem vertex_fibre_uncountable (x : ComplexFibre.XAn) (hx : x.val.support ∈ normalNonKlt) :
    ¬ (Index.f ⁻¹' {x.val.support}).Countable := by
  rw [normal_non_klt_locus.2.1, cone_vertex_range] at hx
  let j := fun y => (PeriodJoint.insertChart .a y).val.support
  have hj : Function.Injective j := by
    intro y z he
    apply PeriodJoint.insert_injective .a
    exact Subtype.ext (Scheme.pt.rational_ext Index.π (PeriodJoint.insertChart .a y).property
      (PeriodJoint.insertChart .a z).property he)
  intro h
  apply uncountable_exceptional x ((PeriodJoint.vertex_iff x).mp hx)
  refine (h.preimage hj).mono ?_
  intro y hy
  change Index.f (PeriodJoint.insertChart .a y).val.support = x.val.support
  rw [← Scheme.pt.support_pt]
  exact congrArg (fun w : ComplexFibre.XAn => w.val.support)
    ((PeriodJoint.down_insert .a y).trans hy)

open private complex_point from ConeBirational

/-- Each point of the centre has a one-dimensional scheme-theoretic fibre.
At its generic point we use the exceptional prime itself; at a closed point
we exclude a zero-dimensional proper fibre by explicit directions on the cone. -/
theorem vertex_fibre_dim (x : Sp D) (hx : x ∈ normalNonKlt) :
    topologicalKrullDim (Index.f.fiber x) = 1 := by
  have hv := hx
  rw [normal_non_klt_locus.2.1,cone_vertex_range] at hv
  obtain ⟨hη,hfη⟩ := heights_at_exceptional
  apply le_antisymm
  · rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
    refine iSup_le fun y => ?_
    let z := Index.f.fiberι x y
    have hz : Index.f z = x := (Index.f.fiberHomeo x y).property
    have hs : z ≤ Exceptional.η := Scheme.le_iff_specializes.mpr
      (Exceptional.generic_spec.specializes ((Singularity.exceptional_iff z).mpr (hz.symm ▸ hv)))
    have he : Order.height z = Order.height x + Order.height y := fibre_height x y
    have h : Order.height y ≤ 1 := by
      by_cases hn : z = Exceptional.η
      · rw [hn] at hz he
        rw [show Order.height x = 1 by rw [← hz, hfη],hη] at he
        exact (ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by rw [← he]; norm_num)
      · have hl := Order.height_add_one_le (lt_of_le_not_ge hs fun k =>
          hn ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp hs)).eq)
        rw [hη,he] at hl
        exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
          ((add_le_add_left (le_add_self : Order.height y ≤ Order.height x + Order.height y) 1).trans
            (hl.trans (by norm_num)))
    exact_mod_cast h
  · by_cases he : x = Index.f Exceptional.η
    · subst x
      let y := (Index.f.fiberHomeo (Index.f Exceptional.η)).symm ⟨Exceptional.η,rfl⟩
      have ht := fibre_height (Index.f Exceptional.η) y
      rw [show Index.f.fiberι _ y = Exceptional.η from Index.f.fiberι_fiberHomeo_symm _ _,hη,hfη] at ht
      have hy : 1 ≤ Order.height y :=
        (ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by rw [← ht]; norm_num)
      exact le_trans (by exact_mod_cast hy) (Scheme.height_le_dim y)
    · obtain ⟨a,ha⟩ := complex_point (Set.singleton_nonempty x)
        (Exceptional.closed_of_strict x hv he).isLocallyClosed
      change a.val.support = x at ha
      subst x
      by_contra! h
      have hzero : topologicalKrullDim (Index.f.fiber a.val.support) ≤ 0 := by
        rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height] at h ⊢
        refine iSup_le fun y => ?_
        have hlt := lt_of_le_of_lt (le_iSup (fun z : Index.f.fiber a.val.support =>
          (Order.height z : WithBot ℕ∞)) y) h
        have hh : Order.height y < 1 := by exact_mod_cast hlt
        simpa using (show Order.height y = 0 by simpa using hh)
      have : IsLocallyNoetherian (Index.f.fiber a.val.support) := by
        unfold Scheme.Hom.fiber; infer_instance
      have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hzero
      have : Finite (Index.f.fiber a.val.support) := finite_of_compact_of_discrete
      exact vertex_fibre_uncountable a hx
        (Set.Finite.countable ((Index.f.fiberHomeo a.val.support).finite_iff.mp inferInstance))

/-- Off the centre the same morphism has a single-point fibre. -/
theorem away_fibre_dim (x : Sp D) (hx : x ∉ normalNonKlt) :
    topologicalKrullDim (Index.f.fiber x) = 0 := by
  rw [normal_non_klt_locus.2.1,cone_vertex_range] at hx
  have ho : x ∈ Glue.away := hx
  have := Glue.isIso_away
  let g := Index.f ∣_ Glue.away
  let U := Index.f ⁻¹ᵁ Glue.away
  have inj : Function.Injective g := g.homeomorph.injective
  have his : (Index.f ⁻¹' {x}).Subsingleton := by
    intro y hy z hz
    change Index.f y = x at hy
    change Index.f z = x at hz
    let a : U.toScheme := ⟨y,show Index.f y ∈ Glue.away by rwa [hy]⟩
    let b : U.toScheme := ⟨z,show Index.f z ∈ Glue.away by rwa [hz]⟩
    have eq (w : U.toScheme) : Glue.away.ι (g w) = Index.f (U.ι w) :=
      congrArg (fun h : U.toScheme ⟶ Sp D => h w) (morphismRestrict_ι Index.f Glue.away)
    apply congrArg U.ι (show a = b from inj ?_)
    apply Glue.away.ι.isOpenEmbedding.injective
    rw [eq,eq]
    exact hy.trans hz.symm
  have : Subsingleton (Index.f ⁻¹' {x}) := ⟨fun a b => Subtype.ext (his a.property b.property)⟩
  have : Subsingleton (Index.f.fiber x) := (Index.f.fiberHomeo x).injective.subsingleton
  obtain ⟨z,hz⟩ := Glue.surjective_blowdown.1 x
  have : Nonempty (Index.f.fiber x) := ⟨(Index.f.fiberHomeo x).symm ⟨z,hz⟩⟩
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_zero]

/-- The contracted-curve locus detects failure of klt, at closed points and
at the generic point of the centre, with no model-dependent hypothesis. -/
theorem normal_non_klt_iff_curve (x : Sp D) :
    x ∈ normalNonKlt ↔ topologicalKrullDim (Index.f.fiber x) = 1 := by
  refine ⟨vertex_fibre_dim x, fun h => Classical.byContradiction fun hn => ?_⟩
  rw [away_fibre_dim x hn] at h
  exact zero_ne_one h

/-- Failure of lifting is precisely the branch value of the *unresolved*
quotient, not every point on the curve where the discrepancy test fails. -/
theorem horizontal_iff_quotient_etale (x : ComplexFibre.XAn) :
    Horizontal PeriodJoint.siegel x ↔
      ∀ y, complexQuotient y = x.val.support → complexQuotient.EtaleAt y := by
  rw [horizontal_iff, cone_period.locus, PeriodJoint.quarter_branch]
  constructor
  · intro hn y hy
    apply (complexQuotient_etale_iff y).mpr
    rw [hy]
    exact fun he => hn (Subtype.ext (Scheme.pt.rational_ext πX x.property
      ComplexFibre.branchPoint.property he))
  · rintro h rfl
    obtain ⟨y,hy⟩ := complexQuotient_surjective.1 ComplexFibre.branchPoint.val.support
    exact (complexQuotient_etale_iff y).mp (h y hy) hy

/-! ## The joint assertion on the two arithmetic witnesses -/

open Q478.Branch.Surface Q478.Branch.Surface.Crossing Q478.Branch.Surface.Resolution
open Q478.Branch.Surface.Sections Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading

/-- The full fibre of the period map must be tested; a single liftable point
with the given period does not rule out a contracted curve. -/
theorem resolved_period_contracts_iff (q : PolarizedOrbit.SiegelTarget 3) :
    (¬ {z : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down z) = q}.Countable) ↔
    ∃ x : ComplexFibre.XAn, PeriodJoint.siegel x = q ∧
      topologicalKrullDim (Index.f.fiber x.val.support) = 1 := by
  simp only [PeriodJoint.resolved_uncountable_iff, ← normal_non_klt_iff_curve,
    normal_non_klt_locus.2.1, cone_vertex_range]
  rfl

/-- §7.1. `Examples` keeps the original affine witnesses, relative dimensions,
integral sections, period maps and resolutions. Only the domain and normality
of the arithmetic quotient and the flat presentations are asserted over the
ground ring here. All new singularity and discrepancy tests are on `Sp D`.
The non-klt points form a curve; the *curve*, not every point on it, is an
lc centre. The unique branch value is a strictly smaller locus. -/
structure JointNormal : Prop extends Examples where
  arithmetic : IsDomain QuotientRing ∧ IsIntegrallyClosed QuotientRing
  flatPresented :
    ((constX Ground).FaithfullyFlat ∧ (constX Ground).FinitePresentation) ∧
    ((algebraMap Ground QuotientRing).FaithfullyFlat ∧
      (algebraMap Ground QuotientRing).FinitePresentation)
  extending : {p | Joint.Extends p}.Infinite ∧ {p | PeriodJoint.Extends p}.Infinite
  normal : Positive.nnNormal (Sp D)
  lc : ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : Positive.nnNormal W)
    (z : W) (hz : Order.coheight z = 1),
    0 ≤ normalLogDiscrepancy p hb hn z hz ∧
    (normalLogDiscrepancy p hb hn z hz = 0 →
      ((W.ptRes z).hom ≫ p).ker = ComplexFibre.vertexInclusion.ker) ∧
    (((W.ptRes z).hom ≫ p).ker ≠ ComplexFibre.vertexInclusion.ker →
      1/2 ≤ normalLogDiscrepancy p hb hn z hz)
  torus : IsPullback ComplexFibre.vertexInclusion vertexBase base vertex ∧
    IsClosedImmersion ComplexFibre.vertexInclusion ∧
    ComplexFibre.vertexInclusion.ker = Glue.vertexIdealX
  centre : ∀ I, IsNormalLCCentre I ↔ I = ComplexFibre.vertexInclusion.ker
  locus : normalNonKlt = {x : Sp D | ¬ IsRegularLocalRing ((Sp D).Os x)} ∧
    normalNonKlt = Set.range ComplexFibre.vertexInclusion ∧
    normalNonKlt = {x | ∃ I, IsNormalLCCentre I ∧ x ∈ I.support} ∧
    topologicalKrullDim normalNonKlt = 1
  divisor : IsIntegral Index.F.subscheme ∧ Smooth (Index.F.subschemeι ≫ Index.π) ∧
    (Index.F.subschemeι ≫ Index.f).ker = ComplexFibre.vertexInclusion.ker ∧
    (∃! z : Index.Y, Order.coheight z = 1 ∧
      ¬ ∃ W : Index.Y.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ Index.f))
  sharp : Order.coheight (Index.f Exceptional.η) = 2 ∧
    normalSquareOrder Index.f Glue.birational_blowdown resolution_nnNormal
      Exceptional.η Exceptional.coheight_eta = -2 ∧
    normalLogDiscrepancy Index.f Glue.birational_blowdown resolution_nnNormal
      Exceptional.η Exceptional.coheight_eta - 1 = -1
  curves : ∀ x : Sp D, (x ∈ normalNonKlt ↔ topologicalKrullDim (Index.f.fiber x) = 1) ∧
    (x ∉ normalNonKlt → topologicalKrullDim (Index.f.fiber x) = 0)
  originalCover : IsPullback complexCoverBase complexQuotient quotientProjection base ∧
    IsFinite complexQuotient ∧ Surjective complexQuotient ∧
    (∀ y, Order.coheight y ≤ 2 → complexQuotient.EtaleAt y) ∧
    (∀ y, complexQuotient.EtaleAt y ↔ complexQuotient y ≠ ComplexFibre.branchPoint.val.support) ∧
    (∃! y, ¬ complexQuotient.EtaleAt y)
  fixed : ∀ y : Sp ComplexCoverRing,
    (((Sp ComplexCoverRing).ptRes y).toRingHom.comp (reflection (fibreParameter ℂ)).toRingHom =
      ((Sp ComplexCoverRing).ptRes y).toRingHom ↔
      complexQuotient y = ComplexFibre.branchPoint.val.support) ∧
    (complexQuotient y = ComplexFibre.branchPoint.val.support →
      let x := fun i => ((Sp ComplexCoverRing).ptRes y).toRingHom (coord (fibreParameter ℂ) i)
      Order.coheight y = 3 ∧ 2 * x .t = 1 ∧ x .a = 0 ∧ x .b = 0 ∧ x .c = 0 ∧ x .d = 0)
  branch : ComplexFibre.branchPoint.val.support ∈ normalNonKlt ∧
    Order.coheight ComplexFibre.branchPoint.val.support = 3 ∧
    ¬ IsNormalLCCentre (Sp.ideal ComplexFibre.branchPoint.val.support.asIdeal)
  liftTest : ∀ x : ComplexFibre.XAn, Horizontal PeriodJoint.siegel x ↔
    ∀ y, complexQuotient y = x.val.support → complexQuotient.EtaleAt y
  contracted : ∀ q, (¬ {z : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down z) = q}.Countable) ↔
    ∃ x : ComplexFibre.XAn, PeriodJoint.siegel x = q ∧
      topologicalKrullDim (Index.f.fiber x.val.support) = 1

/-- No hypotheses on the cover, the normality of its quotient, a chosen
valuation, or a comparison of canonical forms are inputs. -/
theorem theorem_7_1_joint_normal : JointNormal where
  toExamples := theorem_7_1_arithmetic.1
  arithmetic := theorem_7_1_arithmetic.2
  flatPresented := arithmetic_flat_presented
  extending := ⟨infinite_extending_sections.1, infinite_extending_sections.2.mono (fun _ h => h.2)⟩
  normal := quotient_nnNormal
  lc := by
    intro W p _ hb hn z hz
    rw [vertex_kernel]
    exact normal_centre_gap p hb hn z hz
  torus := ⟨vertex_cartesian, ComplexFibre.vertex_closed, vertex_kernel⟩
  centre I := by rw [vertex_kernel]; exact normal_lc_centre_iff I
  locus := normal_non_klt_locus
  divisor := ⟨Exceptional.exceptional_integral, Index.exceptional_smooth,
    exceptional_image_kernel, Exceptional.unique_exceptional_prime⟩
  sharp := ⟨Exceptional.centre_codimension,
    (normal_resolution_order Exceptional.η Exceptional.coheight_eta).1 rfl,
    by rw [normal_exceptional_sharp.1, zero_sub]⟩
  curves x := ⟨normal_non_klt_iff_curve x, away_fibre_dim x⟩
  originalCover := ⟨complexQuotient_cartesian, complexQuotient_finite, complexQuotient_surjective,
    complexQuotient_etale, complexQuotient_etale_iff, complexQuotient_unique_ramification⟩
  fixed y := ⟨complexQuotient_fixed_iff y, fun h => ⟨complexQuotient_branch_codimension y h,
    complexQuotient_branch_coordinates y h⟩⟩
  branch := by
    have hv := quarter_singularity.1
    rw [normal_non_klt_locus.2.1,cone_vertex_range] at hv
    exact ⟨quarter_singularity.1,quarter_singularity.2.1,closed_point_not_lc_centre _
      (Exceptional.closed_of_strict _ hv quarter_singularity.2.2.2)⟩
  liftTest := horizontal_iff_quotient_etale
  contracted := resolved_period_contracts_iff

#print axioms vertex_cartesian
#print axioms vertex_kernel
#print axioms normal_centre_gap
#print axioms normal_lc_centre_iff
#print axioms normal_non_klt_locus
#print axioms closed_point_not_lc_centre
#print axioms exceptional_image_kernel
#print axioms complexQuotient_cartesian
#print axioms complexQuotient_branch_coordinates
#print axioms complexQuotient_fixed_iff
#print axioms complexQuotient_etale_iff
#print axioms complexQuotient_unique_ramification
#print axioms complexQuotient_etale
#print axioms normal_non_klt_iff_curve
#print axioms horizontal_iff_quotient_etale
#print axioms resolved_period_contracts_iff
#print axioms theorem_7_1_joint_normal

end Q478.TheoremSeven
end
