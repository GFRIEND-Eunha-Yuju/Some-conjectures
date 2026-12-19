import ArithmeticSingularity

/-! # §7. The exceptional prime of the arithmetic cone on the complex fibre

Set the radius to zero in each of the two actual blowup rings. This preserves
all direction coordinates and commutes with the time and sign involution.
The descended retractions identify the generic points of the exceptional
charts over a common nonzero direction.
-/
noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open Index Divisorial Singularity
open private evaluate chart_open time radius main_direction chart_hom_ext upScalars
  downScalars base_ext quotient_square from ConeSmooth
open private switch_chart slopeVal from ConeBirational
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
namespace Exceptional
variable (i : Axis)
local instance ringCover : CommRing (Chart i) := (chart i).toCommRing
local instance ringFixed : CommRing (Downstairs i) := (fixed i).toCommRing

private theorem reset_exists : ∃ r : Chart i →+* Chart i,
    r (time i) = time i ∧ r (radius i) = 0 ∧ ∀ j, r (direction i j) = direction i j := by
  apply evaluate i (upScalars i) (time i) 0 (direction i)
    (chart_open i (RingHom.id _)).1 (main_direction i) (directions_sq i).1 (directions_sq i).2
  obtain ⟨h₃,h₂,h₄,h₃'⟩ := vertex_constants
  have h : IsUnit (denom (0 : sixthRing) 0) := by
    simpa [denom] using (((h₃.mul h₂).mul h₄).mul h₃')
  simpa only [zero_mul,denom,map_mul,map_add,map_pow,map_zero,map_sub,map_ofNat,map_one]
    using h.map (upScalars i)

private def reset := (reset_exists i).choose
private lemma reset_comm (x : Chart i) : action i (reset i x) = reset i (action i x) := by
  obtain ⟨ht,hr,hd⟩ := (reset_exists i).choose_spec
  change reset i (time i) = _ at ht
  change reset i (radius i) = _ at hr
  change ∀ j, reset i (direction i j) = _ at hd
  have et : action i (time i) = 1 - time i := by
    rw [time,equivariant,reflection_coord,flipCoords,map_sub,map_one]
  have er : action i (radius i) = radius i := by
    rw [radius,equivariant,show reflection parameter (axis i).val = (axis i).val from (axis i).property]
  have e : (action i).toRingHom.comp (reset i) = (reset i).comp (action i).toRingHom := by
    apply chart_hom_ext
    · change action i (reset i (time i)) = reset i (action i (time i))
      rw [ht,et,map_sub,map_one,ht]
    · change action i (reset i (radius i)) = reset i (action i (radius i))
      rw [hr,er,hr,map_zero]
    · intro j
      change action i (reset i (direction i j)) = reset i (action i (direction i j))
      have ha : action i (direction i .a) = direction i .a := Subtype.ext (localizedAction_fraction i .a)
      have hb : action i (direction i .b) = direction i .b := Subtype.ext (localizedAction_fraction i .b)
      cases j <;> simp only [hd,ha,hb,neg_c,neg_d,map_neg]
  exact RingHom.congr_fun e x

/-- Specialization to the exceptional divisor on the invariant chart, over the sixth ring. -/
def retractRing : Downstairs i →+* Downstairs i :=
  ((reset i).comp (fixed i).val.toRingHom).codRestrict (fixed i).toSubring (fun x => by
    change action i (reset i x.val) = reset i x.val
    rw [reset_comm,show action i x.val = x.val from x.property])

private theorem retract_axis : retractRing i (resolve i (axis i)) = 0 :=
  Subtype.ext (reset_exists i).choose_spec.2.1

/-- The difference is divisible by the radius *in the invariant ring*.
The equivariance and cancellation arguments avoid any assumption of flatness
of the quotient on the unresolved cone. -/
theorem retract_mod (x : Downstairs i) :
    retractRing i x - x ∈ Ideal.span {resolve i (axis i)} := by
  let I := Ideal.span {radius i}
  let m := Ideal.Quotient.mk I
  have e : m.comp (reset i) = m := by
    apply chart_hom_ext
    · exact congrArg m (reset_exists i).choose_spec.1
    · change m (reset i (radius i)) = m (radius i)
      rw [show reset i (radius i) = 0 from (reset_exists i).choose_spec.2.1, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    · intro j
      exact congrArg m ((reset_exists i).choose_spec.2.2 j)
  have hm : (retractRing i x).val - x.val ∈ I :=
    Ideal.Quotient.eq.mp (RingHom.congr_fun e x.val)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hm
  have hfix : action i y = y := by
    apply radial_cancel i
    have h := congrArg (action i) hy
    rw [map_sub, show action i (retractRing i x).val = _ from (retractRing i x).property,
      show action i x.val = x.val from x.property, map_mul, radius, equivariant,
      show reflection parameter (axis i).val = (axis i).val from (axis i).property] at h
    exact h.symm.trans hy
  exact Ideal.mem_span_singleton.mpr ⟨⟨y,hfix⟩,Subtype.ext hy⟩

private lemma over_base :
    (chartMap i ≫ Sp.map (retractRing i)) ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing) =
      πY i ≫ Sp.map (algebraMap sixthRing ℂ) := by
  rw [Category.assoc, ← (quotient_square i).w, ← Category.assoc (Sp.map (retractRing i))]
  change _ ≫ (Sp.map (retractRing i) ≫ Sp.map (resolve i)) ≫ _ = _ ≫ Sp.map (resolve i) ≫ _
  rw [← Sp.map_comp,← Sp.map_comp,← Sp.map_comp]
  exact congrArg (fun φ => chartMap i ≫ Sp.map φ) (base_ext _ _)

private def retract : YSpec i ⟶ YSpec i :=
  (quotient_square i).lift (chartMap i ≫ Sp.map (retractRing i)) (πY i) (over_base i)

private lemma retract_fst : retract i ≫ chartMap i = chartMap i ≫ Sp.map (retractRing i) :=
  (quotient_square i).lift_fst ..
private lemma retract_snd : retract i ≫ πY i = πY i := (quotient_square i).lift_snd ..

private def fieldPt {X : Scheme.{0}} (x : X) : X.pt (X.residueField x) :=
  ⟨X.fromSpecResidueField x⟩
private lemma fieldPt_support {X : Scheme.{0}} (x : X) : (fieldPt x).support = x :=
  X.fromSpecResidueField_apply x _

private lemma mem_chart (x : YSpec i) : Glue.attachChart i x ∈ F.support ↔ x ∈ (E i).support := by
  have he : F.comap (Glue.attachChart i) = E i := by
    rw [F,f,Glue.exc_pull _ (Glue.attach_comm i),Glue.exc_chart]
  rw [← he,support_comap]
  rfl

private lemma ring_test {K : Type} [Field K] (x : (YSpec i).pt K) :
    x.support ∈ (E i).support ↔ ((chartMap i).pt x).toRingHom (resolve i (axis i)) = 0 := by
  rw [E,support_comap]
  change chartMap i x.support ∈ (exceptional i).support ↔ _
  change chartMap i x.support ∈ ((Sp.ideal center).comap (Sp.map (resolve i))).support ↔ _
  rw [Sp.comap_ideal,center_map,Sp.mem_support_ideal,← Scheme.pt.support_pt,
    Sp.support_asIdeal_field,Ideal.span_le,Set.singleton_subset_iff]
  exact RingHom.mem_ker

private lemma in_range (x : YSpec i) : retract i x ∈ (E i).support := by
  have e : ((retract i).pt (fieldPt x)).support = retract i x := by
    rw [Scheme.pt.support_pt,fieldPt_support]
  rw [← e,ring_test,← Scheme.pt.pt_comp,retract_fst,Scheme.pt.pt_comp,Sp.map_pt,Sp.toRingHom_pt,
    RingHom.comp_apply,retract_axis,map_zero]

private lemma fixed_point (x : YSpec i) (hx : x ∈ (E i).support) : retract i x = x := by
  let a := fieldPt x
  have ha : a.support ∈ (E i).support := by rw [fieldPt_support]; exact hx
  have hk : Ideal.span {resolve i (axis i)} ≤ RingHom.ker ((chartMap i).pt a).toRingHom := by
    rw [Ideal.span_le,Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    exact (ring_test i a).mp ha
  have ht : (retract i).pt a = a := by
    apply (quotient_square i).pt_ext
    · rw [← Scheme.pt.pt_comp,retract_fst,Scheme.pt.pt_comp,Sp.map_pt]
      apply Sp.ptEquiv.injective
      change (Sp.pt (((chartMap i).pt a).toRingHom.comp (retractRing i))).toRingHom = ((chartMap i).pt a).toRingHom
      rw [Sp.toRingHom_pt]
      apply RingHom.ext
      intro t
      have h := RingHom.mem_ker.mp (hk (retract_mod i t))
      rw [map_sub,sub_eq_zero] at h
      exact h
    · rw [← Scheme.pt.pt_comp,retract_snd]
  have he := congrArg Scheme.pt.support ht
  rw [Scheme.pt.support_pt,show a.support = x from fieldPt_support x] at he
  exact he

/-- Each open chart of the exceptional divisor has a single generic point.
It is the image of the generic point of the corresponding smooth chart. -/
private theorem chart_generic [Nonempty (YSpec i)] : ∃ z : Y,
    z ∈ F.support ∧ z ∈ Set.range (Glue.attachChart i) ∧
    ∀ x ∈ F.support, x ∈ Set.range (Glue.attachChart i) → z ⤳ x := by
  have := model_integral f Index.smooth Glue.birational_blowdown
  have := (Glue.attachChart i).isOpenEmbedding.irreducibleSpace
  let η := _root_.genericPoint (YSpec i)
  refine ⟨Glue.attachChart i (retract i η), (mem_chart i _).mpr (in_range i η), ⟨_,rfl⟩, ?_⟩
  rintro _ hx ⟨x,rfl⟩
  have hs : η ⤳ x := (genericPoint_spec _).specializes (Set.mem_univ _)
  have ht := hs.map (retract i).continuous
  rw [fixed_point i x ((mem_chart i x).mp hx)] at ht
  exact ht.map (Glue.attachChart i).continuous

/-- A common point on both exceptional charts. We choose slope one above
    the ramified time, where the original quotient cover was not free. -/
private lemma overlap : ∃ w ∈ F.support, w ∈ Set.range (Glue.attachChart .a) ∧
    w ∈ Set.range (Glue.attachChart .b) := by
  obtain ⟨x,hx,hs⟩ := slope_surjective branchPoint (by rw [branch_coords]; rfl) 1
  have hu : IsUnit (slopeVal x.val) := by
    change IsUnit (slope x)
    rw [hs]; exact isUnit_one
  obtain ⟨v,hv,_⟩ := switch_chart x.val hu
  refine ⟨Glue.attachChart .a x.val.support, ?_, ⟨_,rfl⟩, v.support, ?_⟩
  · rw [exceptional_iff,← Scheme.Hom.comp_apply, f, Glue.attach_comm, ← Scheme.pt.support_pt]
    change (contract .a x).val.support ∈ vertexIdealX.support
    rw [hx]
    have h := Q478.TheoremSeven.theorem_7_1_arithmetic.1
    rw [← (Q478.TheoremSeven.cone_branch_iff PeriodJoint.quarterUnit).mpr h.quarter.1]
    exact (h.exceptional _).1
  · exact congrArg Scheme.pt.support hv

/-- The closures of the two generic points coincide even at scheme points
    not rational over ℂ. Both chart images are open in the glued scheme. -/
theorem exceptional_generic : ∃ z : Y, IsGenericPoint z (F.support : Set Y) := by
  obtain ⟨w,hw,ha,hb⟩ := overlap
  have : Nonempty (YSpec .a) := ⟨ha.choose⟩
  have : Nonempty (YSpec .b) := ⟨hb.choose⟩
  obtain ⟨a,haF,haA,ga⟩ := chart_generic .a
  obtain ⟨b,hbF,hbB,gb⟩ := chart_generic .b
  have hbA := (gb w hw hb).mem_open (Glue.attachChart .a).isOpenEmbedding.isOpen_range ha
  have haB := (ga w hw ha).mem_open (Glue.attachChart .b).isOpenEmbedding.isOpen_range hb
  have he : a = b := ((ga b hbF hbA).antisymm (gb a haF haB)).eq
  refine ⟨a, isGenericPoint_def.mpr (Set.Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr haF) F.support.isClosed) ?_)⟩
  intro x hx
  apply specializes_iff_mem_closure.mp
  obtain ⟨i,v,hv⟩ := Glue.chart_cover x
  cases i
  · exact ga x hx ⟨v,hv⟩
  · rw [he]; exact gb x hx ⟨v,hv⟩

theorem exceptional_irreducible : IsIrreducible (F.support : Set Y) :=
  exceptional_generic.choose_spec.isIrreducible

/-- Integrality holds for the actual inverse-image subscheme, without
    replacing it by its reduction. -/
theorem exceptional_integral : IsIntegral F.subscheme := by
  obtain ⟨z,hz⟩ := exceptional_generic
  have h : z ∈ Set.range F.subschemeι := by rw [range_subschemeι]; exact hz.mem
  obtain ⟨w,rfl⟩ := h
  have hg : IsGenericPoint w (Set.univ : Set F.subscheme) := by
    rw [isGenericPoint_def]
    apply Set.eq_univ_of_forall
    intro v
    apply specializes_iff_mem_closure.mp
    apply F.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    apply hz.specializes
    rw [← F.range_subschemeι]
    exact ⟨v,rfl⟩
  have : IrreducibleSpace F.subscheme := (irreducibleSpace_def _).mpr hg.isIrreducible
  have := exceptional_reduced
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The exceptional generic point of the fixed resolution of §7. -/
def η : Y := exceptional_generic.choose

theorem generic_spec : IsGenericPoint η (F.support : Set Y) := exceptional_generic.choose_spec

private theorem prime_iff (z : Y) (hz : z ∈ F.support) : Order.coheight z = 1 ↔ z = η := by
  have := Index.smooth.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [← Glue.exceptional_cartier.maximal_iff hz]
  constructor
  · intro hm
    have h : η ⤳ z := generic_spec.specializes hz
    exact ((Scheme.le_iff_specializes.mp (hm.2 generic_spec.mem
      (Scheme.le_iff_specializes.mpr h))).antisymm h).eq
  · rintro rfl
    exact ⟨generic_spec.mem,fun _ hx _ => Scheme.le_iff_specializes.mpr (generic_spec.specializes hx)⟩

theorem coheight_eta : Order.coheight η = 1 := (prime_iff η generic_spec.mem).mpr rfl

/-- Uniqueness in terms of the non-isomorphism locus, without using a
    preselected exceptional divisor in the statement. -/
theorem unique_exceptional_prime : ∃! z : Y, Order.coheight z = 1 ∧
    ¬ ∃ W : Y.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ f) := by
  have eq (z : Y) : (¬ ∃ W : Y.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ f)) ↔ z ∈ F.support := by
    change _ ↔ z ∈ (F.support : Set Y)
    rw [F,f,Glue.exceptional_eq_nonIso]
    rfl
  exact ⟨η, ⟨coheight_eta,(eq η).mpr generic_spec.mem⟩, fun z h => (prime_iff z ((eq z).mp h.2)).mp h.1⟩

/-- The only log discrepancy zero prime on this resolution. -/
theorem unique_zero_prime : ∃! z : Y, Order.coheight z = 1 ∧ logDiscrepancy f Index.smooth z = 0 := by
  refine ⟨η, ⟨coheight_eta, (resolution_log_discrepancy η coheight_eta).1 generic_spec.mem⟩, ?_⟩
  rintro z ⟨hz,h⟩
  have he : z ∈ F.support := by
    by_contra hn
    exact zero_ne_one (h.symm.trans ((resolution_log_discrepancy z hz).2 hn))
  exact (prime_iff z he).mp hz

/-- The closed centre of this *one* prime is the entire singular locus. -/
theorem centre_iff (x : Sp D) : f η ⤳ x ↔ ¬ IsRegularLocalRing ((Sp D).Os x) := by
  rw [regular_local_iff,not_not]
  constructor
  · intro h
    exact h.mem_closed vertexIdealX.support.isClosed ((exceptional_iff η).mp generic_spec.mem)
  · intro h
    obtain ⟨y,rfl⟩ := Glue.surjective_blowdown.1 x
    exact (generic_spec.specializes ((exceptional_iff y).mpr h)).map f.continuous

open private complex_point from ConeBirational
open scoped TensorProduct
open Q478.TheoremSeven

/-! ## The centre on arbitrary smooth birational models -/

private lemma height_bound (x : Sp D) : Order.coheight x ≤ 3 := by
  have h := Ideal.height_le_ringKrullDim_of_ne_top x.isPrime.ne_top
  rw [idealHeight_eq_coheight (CommRingCat.of D) x, complex_fibre_dim] at h
  exact WithBot.coe_le_coe.mp (show (Order.coheight x : WithBot ℕ∞) ≤ ↑(3 : ℕ∞) by simpa using h)

private lemma height_lower : 2 ≤ Order.coheight (f η) := by
  have h : 1 < Order.coheight (f η) := by
    by_contra! h
    exact (CanonicalClass.big_open _ h) ((exceptional_iff η).mp generic_spec.mem)
  simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr h

private lemma strict_height {x y : Sp D} (h : x ⤳ y) (hne : y ≠ x) :
    Order.coheight x + 1 ≤ Order.coheight y := by
  apply Order.coheight_add_one_le
  exact lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun k =>
    hne ((Scheme.le_iff_specializes.mp k).antisymm h).eq

/-- Since the singular locus has codimension at least two in this threefold,
    every proper specialization of its generic point is closed. -/
theorem closed_of_strict (x : Sp D) (hv : x ∈ vertexIdealX.support) (hne : x ≠ f η) :
    IsClosed ({x} : Set (Sp D)) := by
  have hs : f η ⤳ x := (centre_iff x).mpr (fun hr => (regular_local_iff x).mp hr hv)
  have hx := (add_le_add_left height_lower (1 : ℕ∞)).trans (strict_height hs hne)
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm ?_ subset_closure
  intro y hy
  by_contra hne'
  have h := strict_height (specializes_iff_mem_closure.mpr hy) hne'
  have hf := (add_le_add_left hx (1 : ℕ∞)).trans (h.trans (height_bound y))
  norm_num at hf

variable {Z : Scheme.{0}} (q : Z ⟶ Sp D)

/-- At a closed centre the arithmetic time agrees with some scalar modulo
    the maximal ideal of the source stalk. -/
private theorem fixed_at_complex (z : Z) (x : XAn) (hs : x.val.support = q z) :
    ∃ c : ℂ, ¬ IsUnit ((q ≫ base).spCoord sCoord z - (q ≫ πX).spOs z c) := by
  let l := (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
    (B := QuotientRing)).toRingHom
  let c := x.val.toRingHom (l sCoord)
  have hπ : x.val.toRingHom.comp (algebraMap ℂ D) = RingHom.id ℂ := by
    have he := x.property
    change (Sp.map (algebraMap ℂ D)).pt x.val = Sp.pt (RingHom.id ℂ) at he
    rw [Sp.map_pt] at he
    exact Sp.ptEquiv.symm.injective he
  let d := l sCoord - algebraMap ℂ D c
  have hd : d ∈ (q z).asIdeal := by
    rw [← hs,Sp.support_asIdeal_field,RingHom.mem_ker]
    change x.val.toRingHom (l sCoord - algebraMap ℂ D c) = 0
    rw [map_sub, show x.val.toRingHom (algebraMap ℂ D c) = c from RingHom.congr_fun hπ c]
    exact sub_self c
  refine ⟨c,fun h => ?_⟩
  suffices d ∉ (q z).asIdeal from this hd
  apply (Sp.raw_unit_iff (q z) d).mp
  apply IsUnit.of_map (q.mapOs z)
  change IsUnit (q.spCoord d z)
  rw [show d = l sCoord - algebraMap ℂ D c from rfl, map_sub,Pi.sub_apply]
  rw [Scheme.Hom.spOs_apply,base,πX,Scheme.Hom.spCoord_comp_map,Scheme.Hom.spCoord_comp_map] at h
  exact h

/-- Every prime computing zero on any smooth birational model has exactly
    the same centre as the exceptional prime on the explicit resolution. -/
theorem zero_centre_eq [Smooth (q ≫ πX)] (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (ha : logDiscrepancy q (model_threefold q hb) z = 0) :
    q z = f η := by
  obtain ⟨hv,hu⟩ := zero_centre_variable_time q (model_threefold q hb) hb z hz ha
  by_contra hne
  obtain ⟨x,hx⟩ := complex_point (Set.singleton_nonempty (q z))
    (closed_of_strict (q z) hv hne).isLocallyClosed
  obtain ⟨c,hc⟩ := fixed_at_complex q z x hx
  exact hc (hu c)

/-- The time factor at a prime centred at an integral section detects the
    same branch as the obstruction to a horizontal lift on the quotient. -/
theorem time_at_unit (z : Z) (u : sixthRingˣ) (he : q z = (cx u).val.support) :
    IsUnit (timeFactor q z) ↔ PeriodJoint.value u ≠ 1/4 := by
  rw [timeFactor,base,Scheme.Hom.spCoord_comp_map,Scheme.Hom.spCoord_def,
    Scheme.Hom.rawMap_apply,isUnit_map_iff,Sp.raw_unit_iff,he,Sp.support_asIdeal_field]
  change ¬ _ ∈ RingHom.ker _ ↔ _
  rw [RingHom.mem_ker]
  change (¬ pointEquiv (cx u) (1 ⊗ₜ[sixthRing] signSquare .time) = 0) ↔ _
  have es : pointEquiv (cx u) (1 ⊗ₜ[sixthRing] sCoord) = PeriodJoint.value u :=
    congrArg (fun t => t.1.1) (PeriodJoint.unit_coords u)
  let g := (pointEquiv (cx u)).toRingHom.comp (Algebra.TensorProduct.includeRight
    (R := sixthRing) (A := ℂ) (B := QuotientRing)).toRingHom
  change (¬ g (1 - 4*sCoord) = 0) ↔ _
  change g sCoord = PeriodJoint.value u at es
  rw [map_sub,map_one,map_mul,map_ofNat,es]
  apply not_congr
  rw [sub_eq_zero, eq_div_iff (by norm_num : (4:ℂ) ≠ 0), mul_comm (PeriodJoint.value u)]
  exact eq_comm

/-- The very same exceptional
    prime specializes over every arithmetic unit section, including 1/4. -/
theorem unit_specialization (u : sixthRingˣ) :
    f η ⤳ (cx u).val.support ∧ (cx u).val.support ≠ f η := by
  refine ⟨(centre_iff _).mpr (fun hr => (regular_local_iff _).mp hr
    (theorem_7_1_arithmetic.1.exceptional u).1), ?_⟩
  intro he
  obtain ⟨c,hc⟩ := fixed_at_complex f η (cx u) he
  exact hc ((zero_centre_variable_time f Index.smooth Glue.birational_blowdown η coheight_eta
    ((resolution_log_discrepancy η coheight_eta).1 generic_spec.mem)).2 c)

theorem centre_codimension : Order.coheight (f η) = 2 := by
  obtain ⟨hs,hn⟩ := unit_specialization PeriodJoint.quarterUnit
  have h := (strict_height hs hn).trans (height_bound _)
  apply le_antisymm _ height_lower
  by_contra! ht
  have h' := (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mpr ht
  have hf := (add_le_add_left h' (1 : ℕ∞)).trans h
  norm_num at hf

/-- At the *closed* centre of a unit section the bound is one away from the
    branch, and at least one half at the branch. The divisor computing zero
    over the entire curve is compatible with both of these point bounds. -/
theorem arithmetic_bound [Smooth (q ≫ πX)] (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (u : sixthRingˣ) (he : q z = (cx u).val.support) :
    1 / 2 ≤ logDiscrepancy q (model_threefold q hb) z ∧
      (Horizontal PeriodJoint.siegel (cx u) → 1 ≤ logDiscrepancy q (model_threefold q hb) z) := by
  have ht := (time_at_unit q z u he).trans (theorem_7_1_arithmetic.1.localLifts u).2.symm
  by_cases h : IsUnit (timeFactor q z)
  · obtain ⟨c,hc⟩ := fixed_at_complex q z (cx u) he.symm
    have hf := (cone_log_discrepancy_of_birational q (model_threefold q hb) hb z hz).1
    have hle := ENat.toNat_le_toNat (Ring.ord_le_ord_of_dvd
      (fixed_time_dvd q (model_threefold q hb) z hz c hc h)) hf.ne
    have ha : ((Ring.ord (Z.Os z) (delta q z)).toNat : ℚ) ≤
        (Ring.ord (Z.Os z) (jac q (model_threefold q hb) z ^ 2)).toNat := by exact_mod_cast hle
    unfold logDiscrepancy
    exact ⟨by linarith,fun _ => by linarith⟩
  · exact ⟨branch_log_discrepancy_of_birational q (model_threefold q hb) hb z hz h,
      fun hh => (h (ht.mpr hh)).elim⟩

open CanonicalPullback

open scoped Classical in
/-- The divisor of the pulled-back reflexive generator, coefficient by
    coefficient on the fixed resolution, for every local choice of frame. -/
theorem resolution_order_formula (z : Y) (hz : Order.coheight z = 1)
    (K : Type) [Field K] [Algebra (Y.Os z) K] [IsFractionRing (Y.Os z) K]
    (α : SquareStalk (f z)) (hα : Submodule.span ((Sp D).Os (f z)) {α} = ⊤) :
    stalkOrder f Index.smooth z hz (localPull f Index.smooth z K α) =
      WithZero.exp (if z = η then (-2 : ℤ) else 0) := by
  obtain ⟨hp,hr⟩ := CanonicalPullback.resolution_order z hz K α hα
  by_cases he : z ∈ F.support
  · rw [ite_eq_left ((prime_iff z he).mp hz)]; exact hp he
  · rw [ite_eq_right (show z ≠ η from fun e => he (e.symm ▸ generic_spec.mem))]; exact hr he

#print axioms exceptional_integral
#print axioms unique_exceptional_prime
#print axioms unique_zero_prime
#print axioms centre_iff
#print axioms zero_centre_eq
#print axioms centre_codimension
#print axioms arithmetic_bound
#print axioms resolution_order_formula

end Exceptional
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
