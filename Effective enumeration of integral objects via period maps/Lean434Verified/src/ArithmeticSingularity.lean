import ArithmeticCone
import CanonicalPullback
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Transcendence.Geo.Log.Pole

/-! # §7. Extension of the reflexive square on the geometric quotient -/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors TensorProduct
open Index Divisorial CanonicalClass CanonicalDescent CanonicalPullback
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
namespace Singularity
attribute [local instance] CanonicalClass.rawMod CanonicalClass.commD CanonicalDescent.baseAlg

variable {Z : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3)

/-- Integrality on the complex fibre follows from normality of the arithmetic model
    after scalar extension. -/
theorem fibre_integral : IsIntegral (Sp D) := by
  have : IsDomain D := (Arithmetic.quotient_base_normal ℂ).1
  exact (affine_isIntegral_iff (CommRingCat.of D)).mpr this

theorem integral_of_smooth_birational [Smooth (q ≫ πX)]
    (hb : Scheme.BirationalOver q (𝟙 (Sp D))) : IsIntegral Z := by
  have := fibre_integral
  have := Smooth.isReduced (q ≫ πX)
  obtain ⟨a, ha⟩ := hb
  change a.iso.hom ≫ a.target.ι ≫ 𝟙 _ = a.source.ι ≫ q at ha
  rw [Category.comp_id] at ha
  have : IsOpenImmersion (a.source.ι ≫ q) := by rw [← ha]; infer_instance
  obtain ⟨t, ht⟩ := a.dense_target.nonempty
  have : Nonempty a.source.toScheme := ⟨a.iso.inv ⟨t,ht⟩⟩
  have := (a.source.ι ≫ q).isOpenEmbedding.irreducibleSpace
  have hi := (IrreducibleSpace.isIrreducible_univ a.source.toScheme).image a.source.ι
    a.source.ι.continuous.continuousOn
  rw [Set.image_univ, a.source.range_ι] at hi
  have hc := hi.closure
  rw [a.dense_source.closure_eq] at hc
  have : IrreducibleSpace Z := (irreducibleSpace_def Z).mpr hc
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

include h in
theorem model_integral (hb : Scheme.BirationalOver q (𝟙 (Sp D))) : IsIntegral Z := by
  have := h.smooth
  exact integral_of_smooth_birational q hb

/-- On a DVR the sign of the signed order detects membership in the actual
    local ring. The zero rational section is excluded only from the logarithm. -/
private lemma in_stalk_iff {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {u : K} (hu : Ring.ordFrac R u ≠ 0) :
    u ∈ (algebraMap R K).range ↔ 0 ≤ (Ring.ordFrac R u).log := by
  constructor
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by intro e; simp [e] at hu
    have hn := mem_nonZeroDivisors_of_ne_zero hr
    rw [Ring.ordFrac_eq_ord R hr, Ring.ordMonoidWithZeroHom_eq_coe R hn
      (ENat.natCast_toNat (Ring.ord_ne_top hn)).symm]
    exact Int.natCast_nonneg _
  · intro hv
    obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
    let n := (Ring.ordFrac R u).log.toNat
    have he : Ring.ordFrac R (algebraMap R K (p^n)) = Ring.ordFrac R u := by
      rw [map_pow, map_pow, Ring.ordFrac_irreducible hp, ← WithZero.exp_nsmul, nsmul_eq_mul,
        mul_one, show (n : ℤ) = (Ring.ordFrac R u).log from Int.toNat_of_nonneg hv, WithZero.exp_log hu]
    obtain ⟨a, ha⟩ := Ring.associated_of_ordFrac_eq _ _ he
    exact ⟨a.val * p^n, by rw [map_mul]; exact (Algebra.smul_def _ _).symm.trans ha⟩

open private stalk_dvr from ConeDiscrepancy

private lemma pole_test [IsIntegral Z] {L : Z.Line} {x : Z} {u : Z.Fn}
    [IsNoetherianRing (Z.Os x)] [IsIntegrallyClosed (Z.Os x)]
    (test : ∀ y, y ⤳ x → IsDiscreteValuationRing (Z.Os y) → L.Regular y u) :
    L.Regular x u := by
  have descent (z : Z) : L.Regular z u ↔ u ∈ Set.range ((genericGen z).actMod L.toMod) := by
    rw [LineBundle.regular_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s z, (genericGen z).actMod_regAt (M := L.toMod) hs⟩
    · rintro ⟨a, ha⟩
      obtain ⟨s, hs, rfl⟩ := L.toMod.exists_regAt a
      exact ⟨s, hs, ((genericGen z).actMod_regAt hs).symm.trans ha⟩
  obtain ⟨ι, -, hv⟩ := L.vb x
  exact (descent x).mpr (hv.generic_of_dvr u fun y hy hd => (descent y).mp (test y hy hd))

include h in
private lemma prime_of_dvr [IsIntegral Z] (z : Z) (hd : IsDiscreteValuationRing (Z.Os z)) :
    Order.coheight z = 1 := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isRegularLocalRing
  have := ((q ≫ πX).smoothAt z).isDomain
  rw [Scheme.coheight_of_regular]
  exact_mod_cast IsLocalRing.finrank_CotangentSpace_eq_one_iff.mpr hd

section Integral
variable [IsIntegral Z]

/-- The normalized square is the pullback of the chosen reflexive generator,
    even when expressed as a section of `2K + nE` in the generic frame. -/
theorem twist_coeff (E : Z.IdealSheafData) (hc : E.IsCartier) (n : ℕ) (z : Z) :
    ((canonical (q ≫ πX))^2 * cartierLine E ^ n).coeff z *
      (rationalSquare q h * Z.atGen (cartierSection E) ^ n) =
      pullCoeff q h z Z.Fn generator * algebraMap (Z.Os z) Z.Fn (cartierSection E z) ^ n := by
  rw [LineBundle.coeff_mul, LineBundle.coeff_pow (cartierLine E), mul_mul_mul_comm, rationalSquare_coeff,
    ← mul_pow, ← ((cuts_cartier hc).reg z).toFn, Scheme.algebraMap_fn, pullCoeff_generator]

private lemma order_boundary (E : Z.IdealSheafData) (hc : E.IsCartier) (z : Z)
    (hz : Order.coheight z = 1) :
    stalkOrder q h z hz (algebraMap (Z.Os z) Z.Fn (cartierSection E z)) =
      WithZero.exp ((E.colength z).toNat : ℤ) := by
  have := stalk_dvr h z hz
  have hn := (cuts_cartier hc).regular hc z
  change Ring.ordFrac (Z.Os z) (algebraMap (Z.Os z) Z.Fn (cartierSection E z)) = _
  rw [Ring.ordFrac_eq_ord (Z.Os z) (nonZeroDivisors.ne_zero hn),
    Ring.ordMonoidWithZeroHom_eq_coe (Z.Os z) hn (ENat.natCast_toNat (Ring.ord_ne_top hn)).symm,
    colength, (cuts_cartier hc).stalk]
  rfl

/-- Test a twist in an actual DVR by the signed order and the length of the
    Cartier divisor. No choice of a parameter or of a local generator occurs. -/
theorem regular_at_prime_iff (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (E : Z.IdealSheafData) (hc : E.IsCartier) (n : ℕ) (z : Z) (hz : Order.coheight z = 1) :
    ((canonical (q ≫ πX))^2 * cartierLine E ^ n).Regular z
      (rationalSquare q h * Z.atGen (cartierSection E) ^ n) ↔
      0 ≤ (stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log +
        (n : ℤ) * (E.colength z).toNat := by
  have := stalk_dvr h z hz
  obtain ⟨hn, _, _⟩ := lc_generator q h hb z hz Z.Fn
  have ho := order_boundary q h E hc z hz
  have hu := ho.symm ▸ (WithZero.exp_ne_zero (a := ((E.colength z).toNat : ℤ)))
  rw [LineBundle.Regular, twist_coeff q h E hc n z]
  unfold Scheme.fnLocal
  rw [← Scheme.algebraMap_fn]
  have hne : Ring.ordFrac (Z.Os z) (pullCoeff q h z Z.Fn generator *
      algebraMap (Z.Os z) Z.Fn (cartierSection E z) ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hn (pow_ne_zero _ hu)
  rw [in_stalk_iff hne]
  change 0 ≤ (stalkOrder q h z hz (pullCoeff q h z Z.Fn generator *
    algebraMap (Z.Os z) Z.Fn (cartierSection E z) ^ n)).log ↔ _
  rw [map_mul, map_pow, WithZero.log_mul hn (pow_ne_zero _ hu),
    WithZero.log_pow, ho, WithZero.log_exp, nsmul_eq_mul]

private lemma order_eq (hb : Scheme.BirationalOver q (𝟙 (Sp D))) (z : Z)
    (hz : Order.coheight z = 1) :
    ((stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log : ℚ) / 2 =
      logDiscrepancy q h z - 1 := by
  have hu : IsUnit (Sp.raw (coefficient generator) (q z)) := by
    rw [coefficient_generator, map_one, Pi.one_apply]; exact isUnit_one
  exact (Q478.TheoremSeven.canonical_facts.lc q h hb z hz Z.Fn generator hu).2.1

/-- A local, two-sided extension criterion at *every* point, for any reduced
    Cartier boundary containing the divisors over the vertex. A divisor not
    lying over the vertex imposes no condition, even on a ramification locus. -/
theorem regular_iff_discrepancy (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (E : Z.IdealSheafData) (hc : E.IsCartier) [AlgebraicGeometry.IsReduced E.subscheme]
    (cover : ∀ z : Z, Order.coheight z = 1 → q z ∈ vertexIdealX.support → z ∈ E.support)
    (n : ℕ) (x : Z) :
    ((canonical (q ≫ πX))^2 * cartierLine E ^ n).Regular x
      (rationalSquare q h * Z.atGen (cartierSection E) ^ n) ↔
    ∀ z : Z, z ⤳ x → Order.coheight z = 1 → q z ∈ vertexIdealX.support →
      1 - (n : ℚ) / 2 ≤ logDiscrepancy q h z := by
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ πX)
  have he (z : Z) (hz : Order.coheight z = 1) (hv : q z ∈ vertexIdealX.support) :
      E.colength z = 1 := colength_eq_one ((hc.maximal_iff (cover z hz hv)).mpr hz)
  constructor
  · intro hr z hs hz hv
    have t := (regular_at_prime_iff q h hb E hc n z hz).mp (hr.of_specializes hs)
    rw [he z hz hv, ENat.toNat_one, Nat.cast_one, mul_one] at t
    have tt : 0 ≤ ((stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log : ℚ) + n := by
      exact_mod_cast t
    linarith [order_eq q h hb z hz]
  · intro ht
    have : IsNoetherianRing (Z.Os x) := (inferInstance : IsNoetherianRing (Z.presheaf.stalk x))
    have := normal_of_smooth (q ≫ πX) x
    apply pole_test
    intro z hs hd
    have hz := prime_of_dvr q h z hd
    apply (regular_at_prime_iff q h hb E hc n z hz).mpr
    have eq := order_eq q h hb z hz
    by_cases hv : q z ∈ vertexIdealX.support
    · rw [he z hz hv, ENat.toNat_one, Nat.cast_one, mul_one]
      have tt : 0 ≤ ((stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log : ℚ) + n := by
        linarith [ht z hs hz hv]
      exact_mod_cast tt
    · have tt : 0 ≤ ((stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log : ℚ) := by
        linarith [log_discrepancy_off_vertex q h hb z hz hv]
      exact add_nonneg (by exact_mod_cast tt) (by positivity)

/-- Half-integrality converts the strict inequality in the klt test to
    extension with just one copy of the reduced boundary. -/
theorem one_twist_iff_positive (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (E : Z.IdealSheafData) (hc : E.IsCartier) [AlgebraicGeometry.IsReduced E.subscheme]
    (cover : ∀ z : Z, Order.coheight z = 1 → q z ∈ vertexIdealX.support → z ∈ E.support)
    (x : Z) :
    ((canonical (q ≫ πX))^2 * cartierLine E).Regular x
      (rationalSquare q h * Z.atGen (cartierSection E)) ↔
    ∀ z : Z, z ⤳ x → Order.coheight z = 1 → 0 < logDiscrepancy q h z := by
  have e := regular_iff_discrepancy q h hb E hc cover 1 x
  rw [pow_one, pow_one, Nat.cast_one] at e
  rw [e]
  constructor
  · intro ht z hs hz
    by_cases hv : q z ∈ vertexIdealX.support
    · linarith [ht z hs hz hv]
    · linarith [log_discrepancy_off_vertex q h hb z hz hv]
  · intro ht z hs hz _
    have eq := order_eq q h hb z hz
    let v := (stalkOrder q h z hz (pullCoeff q h z Z.Fn generator)).log
    change (v : ℚ) / 2 = _ at eq
    have hv : (-2 : ℚ) < v := by linarith [ht z hs hz]
    have hv' : (-2 : ℤ) < v := by exact_mod_cast hv
    have hv'' : (-1 : ℚ) ≤ v := by exact_mod_cast (show (-1 : ℤ) ≤ v by omega)
    linarith

end Integral

/-- The section extends globally in the existing logarithmic canonical line
    on every smooth birational NC model. Integrality is a consequence here. -/
theorem log_extension (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (B : Set Z) (hnc : NC (q ≫ πX) B)
    (cover : ∀ z : Z, Order.coheight z = 1 → q z ∈ vertexIdealX.support → z ∈ B) :
    letI := model_integral q h hb
    ∃ s : Z.Raw, (logCanonical (q ≫ πX) B ^ 2).Reg s ∧
      Z.atGen s = rationalSquare q h * Z.atGen (boundarySection B) ^ 2 := by
  let _ := model_integral q h hb
  have := reduced_boundaryIdeal B
  have hcov (z : Z) (hz : Order.coheight z = 1) (hv : q z ∈ vertexIdealX.support) :
      z ∈ (boundaryIdeal B).support := (mem_support_boundaryIdeal hnc.isClosed).mpr (cover z hz hv)
  apply LineBundle.regular_everywhere_iff.mp
  intro x
  rw [logCanonical, mul_pow]
  apply (regular_iff_discrepancy q h hb _ hnc.isCartier hcov 2 x).mpr
  intro z _ hz _
  norm_num
  exact (cone_log_discrepancy_of_birational q h hb z hz).2.2.2.2

/-! ## The resolution constructed in §7 -/

theorem exceptional_iff (x : Y) : x ∈ F.support ↔ f x ∈ vertexIdealX.support := by
  rw [F, Glue.exc_eq_comap, support_comap]
  rfl

theorem exceptional_snc : SNC π F.support := by
  refine ⟨Unit, fun _ => F, ?_, fun x => ⟨fun h => ⟨(), h⟩, fun ⟨_,h⟩ => h⟩⟩
  rw [Scheme.Hom.snc_iff]
  intro x
  have := Index.smooth.smooth
  by_cases hx : x ∈ F.support
  · exact Scheme.Hom.SNCAt.of_coord (fun _ => Glue.exceptional_cartier.fg.fgAt x)
      (exceptional_coord x hx) (e := Subtype.val) Subtype.val_injective
      (fun _ => (cuts_cartier Glue.exceptional_cartier).stalk x)
  · exact Scheme.Hom.SNCAt.of_inactive (fun _ => hx) (π.smoothAt x)

/-- Every point of the exceptional preimage, including points over the time
    branch, belongs to a prime with log discrepancy zero. -/
theorem zero_prime_over (x : Y) (hx : x ∈ F.support) :
    ∃ z : Y, z ⤳ x ∧ Order.coheight z = 1 ∧ z ∈ F.support ∧ logDiscrepancy f Index.smooth z = 0 := by
  have := Index.smooth.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨z, hzx, hm⟩ := exists_maximal_ge hx
  have hz := Glue.exceptional_cartier.coheight hm
  exact ⟨z, Scheme.le_iff_specializes.mp hzx, hz, hm.1, (resolution_log_discrepancy z hz).1 hm.1⟩

local instance integralResolution : IsIntegral Y :=
  model_integral f Index.smooth Glue.birational_blowdown

/-- The sharp pole threshold on the glued resolution at every scheme point. -/
theorem resolution_threshold (n : ℕ) (x : Y) :
    ((canonical π)^2 * cartierLine F ^ n).Regular x
      (rationalSquare f Index.smooth * Y.atGen (cartierSection F) ^ n) ↔
      x ∉ F.support ∨ 2 ≤ n := by
  have := exceptional_reduced
  rw [regular_iff_discrepancy f Index.smooth Glue.birational_blowdown F Glue.exceptional_cartier
    (fun z _ => (exceptional_iff z).mpr)]
  constructor
  · intro hr
    by_cases hx : x ∈ F.support
    · obtain ⟨z, hs, hz, he, ha⟩ := zero_prime_over x hx
      have ht := hr z hs hz ((exceptional_iff z).mp he)
      right
      have ht' : (2 : ℚ) ≤ n := by linarith
      exact_mod_cast ht'
    · exact Or.inl hx
  · intro hn z hs hz hv
    have he := (exceptional_iff z).mpr hv
    have hnx : x ∈ F.support := hs.mem_closed F.support.isClosed he
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn.resolve_left (not_not.mpr hnx)
    linarith [(resolution_log_discrepancy z hz).1 he]

/-- Global extension with the logarithmic twist on the particular resolution,
    and failure with even a single copy of the exceptional divisor. -/
theorem lc_not_klt_extension :
    (∃ s : Y.Raw, (logCanonical π F.support ^ 2).Reg s ∧
      Y.atGen s = rationalSquare f Index.smooth * Y.atGen (boundarySection F.support) ^ 2) ∧
    ¬ ∃ s : Y.Raw, (canonical π ^ 2 * boundaryLine F.support).Reg s ∧
      Y.atGen s = rationalSquare f Index.smooth * Y.atGen (boundarySection F.support) := by
  refine ⟨log_extension f Index.smooth Glue.birational_blowdown _ exceptional_snc.nc
    (fun z _ => (exceptional_iff z).mpr), ?_⟩
  have := exceptional_reduced
  have he : boundaryIdeal (F.support : Set Y) = F := by
    rw [boundaryIdeal_of_isClosed F.support.isClosed]
    exact vanishingIdeal_support_of_reduced F
  rw [boundaryLine, boundarySection, he]
  obtain ⟨z, _, hz, _⟩ := Q478.TheoremSeven.canonical_facts.sharp
  intro ht
  have h1 := LineBundle.regular_everywhere_iff.mpr ht z
  have e := resolution_threshold 1 z
  rw [pow_one, pow_one] at e
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) ((e.mp h1).resolve_left (not_not.mpr hz))

#print axioms regular_iff_discrepancy
#print axioms log_extension
#print axioms lc_not_klt_extension

/-! ## Intrinsic singular locus of the arithmetic example over ℂ -/

/-- Clearing the denominator at a stalk. We retain the zero-denominator case
    until after pullback, so no assumption on the behaviour of the discriminant
    along a restricted open is needed. -/
private lemma regular_square_iff [IsIntegral Z] (x : Z) :
    (canonical (q ≫ πX) ^ 2).Regular x (rationalSquare q h) ↔
      delta q x = 0 ∨ delta q x ∣ jac q h x ^ 2 := by
  rw [LineBundle.Regular, rationalSquare_coeff, squareCoeff, Scheme.algebraMap_fn]
  by_cases hd : delta q x = 0
  · simp [hd]
  rw [or_iff_right hd]
  have hn : Z.toFn x (delta q x) ≠ 0 := (map_ne_zero_iff _ (Z.toFn_injective x)).mpr hd
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Z.toFn_injective x (by rw [map_mul, mul_comm]; exact ((eq_div_iff hn).mp ha).symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (eq_div_iff hn).mpr (by rw [ha, map_mul, mul_comm])⟩

/-- Hartogs across codimension two on a smooth open of the quotient. -/
private lemma regular_on_smooth_open [IsOpenImmersion q] (x : Z) :
    delta q x = 0 ∨ delta q x ∣ jac q h x ^ 2 := by
  have := fibre_integral
  have : Nonempty Z := ⟨x⟩
  have := isIntegral_of_isOpenImmersion q
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ πX)
  have : IsNoetherianRing (Z.Os x) := (inferInstance : IsNoetherianRing (Z.presheaf.stalk x))
  have := normal_of_smooth (q ≫ πX) x
  apply (regular_square_iff q h x).mp
  apply pole_test
  intro y _ hd
  have hy : q y ∈ punctured := big_open _ (by
    rw [coheight_eq_of_isOpenImmersion q, prime_of_dvr q h y hd])
  exact (regular_square_iff q h y).mpr (.inr (delta_dvd_jac_sq_off_vertex q h y hy))

private lemma smooth_at_punctured (x : Sp D) (hu : x ∈ punctured) : πX.SmoothAt x := by
  have := smooth_U.smooth
  exact ((j ≫ πX).smoothAt ⟨x,hu⟩).of_open

/-- A smooth point has relative dimension three, by generization to the
    known punctured open in the integral complex fibre. -/
private lemma rdim_three (x : Sp D) (hs : πX.SmoothAt x) : πX.rdim x = 3 := by
  have := fibre_integral
  let η := _root_.genericPoint (Sp D)
  have hx : x ≤ η := Scheme.le_iff_specializes.mpr ((genericPoint_spec _).specializes (Set.mem_univ _))
  have hη : η ∈ punctured := generic_mem_punctured isMax_top
  let u : U := ⟨η,hη⟩
  have ht := smooth_U.rdim u
  rw [((j.etaleAt u).smoothAt).rdim_comp (smooth_at_punctured (j u) hη), (j.etaleAt u).rdim,
    zero_add] at ht
  exact (hs.rdim_of_le hx).symm.trans ht

/-- A smooth centre cannot support a pole on any smooth model. The comparison
    uses the actual Jacobian of the map on the inverse image of the open. -/
theorem regular_over_smooth [IsIntegral Z] (x : Z) (hs : πX.SmoothAt (q x)) :
    (canonical (q ≫ πX) ^ 2).Regular x (rationalSquare q h) := by
  obtain ⟨W, hx, hw⟩ := hs.nhds
  have l : SmoothN (W.ι ≫ πX) 3 := by
    refine ⟨hw, fun w => ?_⟩
    have ht := ((W.ι ≫ πX).smoothAt w).of_open
    rw [((W.ι.etaleAt w).smoothAt).rdim_comp ht, (W.ι.etaleAt w).rdim, zero_add]
    exact rdim_three _ ht
  let V := q ⁻¹ᵁ W
  let y : V.toScheme := ⟨x,hx⟩
  let r := q ∣_ W
  have e : r ≫ W.ι = V.ι ≫ q := morphismRestrict_ι q W
  have k : SmoothN ((V.ι ≫ q) ≫ πX) 3 := by rw [Category.assoc]; exact h.precomp V.ι
  have ev : V.ι ≫ q = V.ι ≫ q := rfl
  have hd : Glue.disc (V.ι ≫ q) y = 0 ∨ Glue.disc (V.ι ≫ q) y ∣ Glue.vol (V.ι ≫ q) k y ^ 2 := by
    rw [← Glue.disc_pull r e, Glue.vol_pull r e l k, Pi.mul_apply, mul_pow,
      Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← map_pow]
    rcases regular_on_smooth_open W.ι l (r y) with hz | ha
    · exact Or.inl ((congrArg (r.mapOs y) hz).trans (map_zero _))
    · exact Or.inr (dvd_mul_of_dvd_right (map_dvd (r.mapOs y) ha) _)
  apply (regular_square_iff q h x).mpr
  rw [← Glue.disc_pull V.ι ev, Glue.vol_pull V.ι ev h k, Pi.mul_apply, mul_pow,
    Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← map_pow] at hd
  rcases hd with hz | ha
  · left
    have hz' : V.ι.mapOs y 0 ∣ V.ι.mapOs y (Glue.disc q (V.ι y)) := by rw [hz]; exact dvd_zero _
    exact zero_dvd_iff.mp (dvd_of_mapOs_dvd V.ι y hz')
  · have hj := (h.isUnit_jacobian k (Glue.over_base V.ι ev) (V.ι.etaleAt y)).pow 2
    exact Or.inr (dvd_of_mapOs_dvd V.ι y ((hj.dvd_mul_left).mp ha))

/-- The non-smooth locus of the *original quotient*, including the time
    branch and all non-closed points, is exactly the image of the vertex. -/
theorem smooth_iff_off_vertex (x : Sp D) : πX.SmoothAt x ↔ x ∉ vertexIdealX.support := by
  refine ⟨fun hs => ?_, smooth_at_punctured x⟩
  obtain ⟨z, rfl⟩ := Glue.surjective_blowdown.1 x
  have hr := regular_over_smooth f Index.smooth z hs
  have he := resolution_threshold 0 z
  rw [pow_zero, pow_zero, mul_one, mul_one] at he
  exact mt (exceptional_iff z).mpr ((he.mp hr).resolve_right (by decide))

#print axioms smooth_iff_off_vertex

open private ft_X from ConeBirational

/-- The conclusion can equivalently be read in terms of the local rings,
    with no choice of a smooth neighbourhood in the statement. -/
theorem regular_local_iff (x : Sp D) : IsRegularLocalRing ((Sp D).Os x) ↔ x ∉ vertexIdealX.support := by
  have := ft_X
  rw [← Scheme.Hom.smoothAt_iff_regular (f := πX), smooth_iff_off_vertex]

/-- Smoothness and birationality force the relative dimension. -/
theorem model_threefold [Smooth (q ≫ πX)] (hb : Scheme.BirationalOver q (𝟙 (Sp D))) :
    SmoothN (q ≫ πX) 3 := by
  have := integral_of_smooth_birational q hb
  obtain ⟨w, hp, he⟩ := (dense_etale_of_birational q hb).nonempty
  have hs := smooth_at_punctured (q w) hp
  have hw := he.smoothAt.rdim_comp hs
  rw [he.rdim, rdim_three _ hs, zero_add] at hw
  have e (z : Z) := ((q ≫ πX).smoothAt z).rdim_of_le (y := _root_.genericPoint Z) le_top
  exact ⟨inferInstance, fun z => (e z).symm.trans ((e w).trans hw)⟩

/-- Every singular point belongs to the closed centre of a zero-discrepancy
    prime on the fixed proper resolution. Its order is independent of the
    local reflexive generator and of the realization of the fraction field. -/
theorem non_klt_locus (x : Sp D) :
    ¬ IsRegularLocalRing ((Sp D).Os x) ↔
    ∃ z : Y, ∃ hz : Order.coheight z = 1, f z ⤳ x ∧ logDiscrepancy f Index.smooth z = 0 ∧
      ∀ (K : Type) [Field K] [Algebra (Y.Os z) K] [IsFractionRing (Y.Os z) K]
        (α : SquareStalk (f z)), Submodule.span ((Sp D).Os (f z)) {α} = ⊤ →
        stalkOrder f Index.smooth z hz (localPull f Index.smooth z K α) =
          WithZero.exp (-2 : ℤ) := by
  rw [regular_local_iff, not_not]
  constructor
  · intro hv
    obtain ⟨x, rfl⟩ := Glue.surjective_blowdown.1 x
    obtain ⟨z, hs, hz, he, ha⟩ := zero_prime_over x ((exceptional_iff x).mpr hv)
    exact ⟨z, hz, hs.map f.continuous, ha, fun K _ _ _ α hα =>
      (CanonicalPullback.resolution_order z hz K α hα).1 he⟩
  · rintro ⟨z, hz, hs, ha, _⟩
    exact hs.mem_closed vertexIdealX.support.isClosed
      (zero_centre_of_birational f Index.smooth Glue.birational_blowdown z hz ha).1

/-- Test strict positivity on every proper smooth birational model. Here
    `q z ⤳ x` means that the closed centre contains `x`, not that the generic
    point of that centre is required to equal `x`. -/
theorem regular_iff_klt (x : Sp D) :
    IsRegularLocalRing ((Sp D).Os x) ↔
    ∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [IsProper p] [Smooth (p ≫ πX)]
      (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W),
      Order.coheight z = 1 → p z ⤳ x → 0 < logDiscrepancy p (model_threefold p hb) z := by
  constructor
  · intro hr W p _ _ hb z hz hs
    have hp : p z ∈ punctured := hs.mem_open punctured.isOpen ((regular_local_iff x).mp hr)
    exact lt_of_lt_of_le zero_lt_one (log_discrepancy_off_vertex p (model_threefold p hb) hb z hz hp)
  · intro hk
    by_contra hnr
    obtain ⟨z, hz, hs, ha, _⟩ := (non_klt_locus x).mp hnr
    have := Glue.proper_blowdown
    have := Index.smooth.smooth
    exact (ne_of_gt (hk f Glue.birational_blowdown z hz hs)) ha

/-- The locus where the actual logarithmic extension with one boundary copy
    fails on the resolution is the full inverse image of the singular locus. -/
theorem resolution_one_twist_iff (y : Y) :
    (canonical π ^ 2 * cartierLine F).Regular y
      (rationalSquare f Index.smooth * Y.atGen (cartierSection F)) ↔
    IsRegularLocalRing ((Sp D).Os (f y)) := by
  have he := resolution_threshold 1 y
  rw [pow_one, pow_one, or_iff_left (by decide : ¬ 2 ≤ (1 : ℕ)), exceptional_iff] at he
  exact he.trans (regular_local_iff _).symm

#print axioms regular_iff_klt
#print axioms non_klt_locus
#print axioms resolution_one_twist_iff
