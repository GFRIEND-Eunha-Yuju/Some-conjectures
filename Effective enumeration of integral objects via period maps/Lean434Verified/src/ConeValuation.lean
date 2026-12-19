import ConeIndex
import ConeBirational
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-!
# Divisorial valuations of the §7 quotient cone

The ordered volume on the punctured quotient cuts the discriminant after
squaring. We transport it to smooth models and use equality of germs in the
canonical line to pass from the generic locus to arbitrary stalks.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors
open Topology Filter

set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

namespace Divisorial

/-- This is nonvanishing as a germ, including at points of the branch divisor. -/
theorem punctured_jac_ne (u : Index.U) : jac Index.j Index.smooth_U u ≠ 0 := by
  have hv := Index.quotient_cuts.regular Index.disc_U u
  rw [Pi.pow_apply] at hv
  change Glue.vol Index.j Index.smooth_U u ≠ 0
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hv
  exact nonZeroDivisors.ne_zero hv rfl

variable {Z W : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3)

lemma reg_jac : (canonical (q ≫ πX)).Reg (jac q h) := by
  intro z
  exact h.cot.regAt_volume (t := fun j x => cotangent.dx _ x (Glue.ordered q j x))
    (fun j => cotangent.regAt_dx _ (by fin_cases j <;> exact (q ≫ base).regAt_spCoord _ _))

/-- Nonzero on a dense set of stalks implies nonzero in *every* stalk. This
uses the sheaf of the canonical line, not continuity of a raw function. -/
lemma jac_ne_of_dense (hd : Dense {x | jac q h x ≠ 0}) (z : Z) : jac q h z ≠ 0 := by
  intro he
  have hz : ∀ᶠ y in 𝓝 z, jac q h y = 0 :=
    Sheets.RegAt.eventuallyEq (reg_jac q h z) ((canonical (q ≫ πX)).regAt_zero z) he
  exact (mem_closure_iff_frequently.mp (hd z)) (hz.mono fun _ hy hn => hn hy)

private lemma mapOs_injective {T : Scheme.{0}} (r : W ⟶ T) {x : W}
    (he : r.EtaleAt x) : Function.Injective (r.mapOs x) := by
  let := (r.mapOs x).toAlgebra
  have : Module.Flat (T.Os (r x)) (W.Os x) := he.smoothAt.flat
  have : IsLocalHom (algebraMap (T.Os (r x)) (W.Os x)) :=
    inferInstanceAs (IsLocalHom (r.mapOs x))
  have hf : (r.mapOs x).FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hf.injective

/-- On an open neighbourhood of a point lying over the punctured quotient the
Jacobian of an étale comparison is a unit. Its map of stalks is faithfully flat. -/
lemma jac_ne_of_etaleAt (z : Z) (hu : q z ∈ Index.punctured) (he : q.EtaleAt z) :
    jac q h z ≠ 0 := by
  let V := q ⁻¹ᵁ Index.punctured
  let x : V.toScheme := ⟨z, hu⟩
  let r : V.toScheme ⟶ Index.U := q ∣_ Index.punctured
  have e : r ≫ Index.j = V.ι ≫ q := morphismRestrict_ι q Index.punctured
  have hr : r.EtaleAt x := by
    have hc : (r ≫ Index.j).EtaleAt x := by
      rw [e]
      exact (V.ι.etaleAt x).comp he
    exact hc.of_comp (Index.j.etaleAt _)
  have k : SmoothN ((V.ι ≫ q) ≫ πX) 3 := by rw [Category.assoc]; exact h.precomp V.ι
  have := k.smooth
  have := (((V.ι ≫ q) ≫ πX).smoothAt x).isDomain
  have hn : Glue.vol (V.ι ≫ q) k x ≠ 0 := by
    rw [Glue.vol_pull r e Index.smooth_U k, Pi.mul_apply, Scheme.Hom.rawMap_apply]
    exact mul_ne_zero (Index.smooth_U.isUnit_jacobian k (Glue.over_base r e) hr).ne_zero
      ((map_ne_zero_iff _ (mapOs_injective r hr)).mpr (punctured_jac_ne _))
  intro hz
  change Glue.vol q h (V.ι x) = 0 at hz
  rw [Glue.vol_pull V.ι (r := V.ι ≫ q) rfl h k, Pi.mul_apply, Scheme.Hom.rawMap_apply,
    hz, map_zero, mul_zero] at hn
  exact hn rfl

/-- No connectedness or properness requirement. -/
theorem jac_ne_of_dense_etale
    (hd : Dense {x | q x ∈ Index.punctured ∧ q.EtaleAt x}) (z : Z) : jac q h z ≠ 0 :=
  jac_ne_of_dense q h (hd.mono fun x hx => jac_ne_of_etaleAt q h x hx.1 hx.2) z

/-- The dense partial isomorphism of the given morphism meets the punctured
quotient densely, even if there are several components. -/
theorem dense_etale_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D))) :
    Dense {x | q x ∈ Index.punctured ∧ q.EtaleAt x} := by
  obtain ⟨a, ha⟩ := hb
  change a.iso.hom ≫ a.target.ι ≫ 𝟙 _ = a.source.ι ≫ q at ha
  rw [Category.comp_id] at ha
  have : IsOpenImmersion (a.source.ι ≫ q) := by rw [← ha]; infer_instance
  have hd : Dense (Index.punctured : Set (Sp D)) := Glue.dense_away
  have hs : DenseRange a.source.ι := by
    change Dense (Set.range a.source.ι)
    rw [a.source.range_ι]
    exact a.dense_source
  apply (hs.dense_image a.source.ι.continuous
    (hd.preimage (a.source.ι ≫ q).isOpenEmbedding.isOpenMap)).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hx, ((a.source.ι ≫ q).etaleAt x).of_open⟩

theorem jac_ne_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D))) (z : Z) :
    jac q h z ≠ 0 :=
  jac_ne_of_dense_etale q h (dense_etale_of_birational q hb) z

/-! ## Generic separability from the geometry of smooth complex threefolds -/

private lemma etaleAt_of_generic {T : Scheme.{0}} {π : T ⟶ Sp ℂ} (r : W ⟶ T)
    (k : SmoothN π 3) (l : SmoothN (r ≫ π) 3) (x : W)
    (hx : IsMax x) (hy : IsMax (r x)) : r.EtaleAt x := by
  have := k.smooth
  have := l.smooth
  have := (π.smoothAt (r x)).isDomain
  have := ((r ≫ π).smoothAt x).isDomain
  let := (Scheme.isField_os_of_isMax hx).toField
  let := (Scheme.isField_os_of_isMax hy).toField
  have hc : CharZero (T.Os (r x)) := by
    let φ := (π.pt (T.ptOs (r x))).toRingHom
    exact ⟨fun a b e => Nat.cast_injective (R := ℂ) (φ.injective (by
      rw [map_natCast, map_natCast]; exact e))⟩
  have hf : r.FPAt x := ((r ≫ π).fpAt x).of_comp (π.fpAt _)
  have hs : r.SmoothAt x := ⟨hf, RingHom.FormallySmooth.of_perfectField hf.essFiniteType⟩
  refine Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hs, ?_⟩
  have e := hs.rdim_comp (π.smoothAt _)
  rw [k.rdim, l.rdim] at e
  omega

open private ft_X from ConeBirational

lemma generic_mem_punctured {y : Sp D} (hy : IsMax y) : y ∈ Index.punctured := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have hd : Dense (Index.punctured : Set (Sp D)) := Glue.dense_away
  obtain ⟨t, ht, hyt⟩ := (Scheme.mem_closure_open_iff Index.punctured.isOpen).mp (hd y)
  exact (show y ⤳ t from hy hyt).mem_open Index.punctured.isOpen ht

private lemma max_on_open {T : Scheme.{0}} (i : W ⟶ T) [IsOpenImmersion i] (x : W)
    (hx : IsMax (i x)) : IsMax x := by
  rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion i]
  exact Order.coheight_eq_zero.mpr hx

include h in
/-- At a generic point mapping to a generic point of the quotient, the map is
étale. The two stalks are fields of characteristic zero and the relative
dimension is zero by additivity. No finiteness of the global map is needed. -/
theorem etaleAt_of_generic_image (x : Z) (hx : IsMax x) (hy : IsMax (q x)) :
    q.EtaleAt x := by
  let V := q ⁻¹ᵁ Index.punctured
  let u : V.toScheme := ⟨x, generic_mem_punctured hy⟩
  let r : V.toScheme ⟶ Index.U := q ∣_ Index.punctured
  have e : r ≫ Index.j = V.ι ≫ q := morphismRestrict_ι q Index.punctured
  have k : SmoothN (r ≫ Index.j ≫ πX) 3 := by
    rw [← Category.assoc, e, Category.assoc]
    exact h.precomp V.ι
  have hm : IsMax (Index.j (r u)) := by
    rw [← Scheme.Hom.comp_apply, e]; exact hy
  have hr := etaleAt_of_generic r Index.smooth_U k u
    (max_on_open V.ι u hx) (max_on_open Index.j _ hm)
  have he := hr.comp (Index.j.etaleAt _)
  rw [e] at he
  exact he.of_open

/-- Componentwise dominance suffices. In particular there is no assumption on
the complement of a dense open in the source, or on a chosen resolution. -/
theorem jac_ne_of_generic_images (hg : ∀ x, IsMax x → IsMax (q x)) (z : Z) :
    jac q h z ≠ 0 := by
  apply jac_ne_of_dense_etale q h _ z
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Z))).mono
  intro x hx
  have hm := Scheme.isMax_iff_generic.mpr hx
  exact ⟨generic_mem_punctured (hg x hm), etaleAt_of_generic_image q h x hm (hg x hm)⟩

/-- A connected smooth source over the complex numbers is integral. Dominance
then sends its unique generic point to a generic point of the quotient. -/
theorem jac_ne_of_dominant [ConnectedSpace Z] [IsDominant q] (z : Z) : jac q h z ≠ 0 := by
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ πX)
  have := Scheme.isIntegral_of_domain (X := Z) fun x => ((q ≫ πX).smoothAt x).isDomain
  apply jac_ne_of_generic_images q h _ z
  intro x hx
  have htop : x ⤳ _root_.genericPoint Z := hx le_top
  have hi := (genericPoint_spec Z).image q.continuous
  rw [Set.image_univ, q.denseRange.closure_range] at hi
  exact fun y _ => (htop.map q.continuous).trans (hi.specializes (Set.mem_univ y))

/-! ## Log discrepancies on smooth models -/

/-- Every prime on a smooth model birational over the quotient. The morphism
need not be proper and need not factor through the explicit blowup. -/
theorem cone_log_discrepancy_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) :
    Ring.ord (Z.Os z) (jac q h z ^ 2) < ⊤ ∧
    Ring.ord (Z.Os z) (delta q z) < ⊤ ∧
    Ring.ord (Z.Os z) (timeFactor q z) < ⊤ ∧
    ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) / 2 ≤ logDiscrepancy q h z ∧
    0 ≤ logDiscrepancy q h z :=
  cone_log_discrepancy q h z hz (jac_ne_of_birational q h hb z)

/-- Dominance alone suffices for connected smooth sources. -/
theorem cone_log_discrepancy_of_dominant [ConnectedSpace Z] [IsDominant q]
    (z : Z) (hz : Order.coheight z = 1) :
    Ring.ord (Z.Os z) (jac q h z ^ 2) < ⊤ ∧
    Ring.ord (Z.Os z) (delta q z) < ⊤ ∧
    Ring.ord (Z.Os z) (timeFactor q z) < ⊤ ∧
    ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) / 2 ≤ logDiscrepancy q h z ∧
    0 ≤ logDiscrepancy q h z :=
  cone_log_discrepancy q h z hz (jac_ne_of_dominant q h z)

theorem branch_log_discrepancy_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (ht : ¬ IsUnit (timeFactor q z)) :
    1 / 2 ≤ logDiscrepancy q h z :=
  branch_log_discrepancy q h z hz (jac_ne_of_birational q h hb z) ht

theorem branch_log_discrepancy_of_dominant [ConnectedSpace Z] [IsDominant q]
    (z : Z) (hz : Order.coheight z = 1) (ht : ¬ IsUnit (timeFactor q z)) :
    1 / 2 ≤ logDiscrepancy q h z :=
  branch_log_discrepancy q h z hz (jac_ne_of_dominant q h z) ht

/-- The exceptional primes and only those primes on the glued resolution
compute zero. Elsewhere the log discrepancy on this model is one. -/
theorem resolution_log_discrepancy (z : Index.Y) (hz : Order.coheight z = 1) :
    (z ∈ Index.F.support → logDiscrepancy Index.f Index.smooth z = 0) ∧
    (z ∉ Index.F.support → logDiscrepancy Index.f Index.smooth z = 1) := by
  constructor
  · intro he
    exact (congrArg (fun r : ℚ => 1 + r) (Index.discrepancy_minus_one hz he)).trans
      (by norm_num)
  · intro he
    exact (congrArg (fun r : ℚ => 1 + r) (Index.discrepancy_zero hz he)).trans (by norm_num)

/-- Sharpness in the actual example. The exceptional prime lies over the
vertex but is not contained in the ramified time fibre. -/
theorem resolution_zero_prime : ∃ z : Index.Y, Order.coheight z = 1 ∧ z ∈ Index.F.support ∧
    logDiscrepancy Index.f Index.smooth z = 0 ∧ IsUnit (timeFactor Index.f z) := by
  obtain ⟨z,hz,he,_⟩ := Index.exceptional_prime
  have ha := (resolution_log_discrepancy z hz).1 he
  refine ⟨z, hz, he, ha, ?_⟩
  by_contra ht
  have hb := branch_log_discrepancy_of_birational Index.f Index.smooth
    Glue.birational_blowdown z hz ht
  rw [ha] at hb
  norm_num at hb

open private stalk_dvr from ConeDiscrepancy

/-! ## The rational bicanonical section and its valuation -/

/-- The coefficient in the chosen stalk frame of the canonical square, computed
in any fraction field of the stalk. -/
def squareCoeff (z : Z) (K : Type) [Field K] [Algebra (Z.Os z) K] : K :=
  algebraMap (Z.Os z) K (jac q h z ^ 2) / algebraMap (Z.Os z) K (delta q z)

/-- The *actual* order homomorphism of a height-one stalk, written
multiplicatively so zero is distinct from every integer order. -/
def stalkOrder (z : Z) (hz : Order.coheight z = 1) {K : Type} [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] : K →*₀ WithZero (Multiplicative ℤ) := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  exact Ring.ordFrac (Z.Os z)

private lemma order_of_fraction {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Ring.ordFrac R (algebraMap R K a / algebraMap R K b) =
    WithZero.exp (((Ring.ord R a).toNat : ℤ) - (Ring.ord R b).toNat) := by
  have hna := mem_nonZeroDivisors_of_ne_zero ha
  have hnb := mem_nonZeroDivisors_of_ne_zero hb
  rw [map_div₀, Ring.ordFrac_eq_ord R ha, Ring.ordFrac_eq_ord R hb,
    Ring.ordMonoidWithZeroHom_eq_coe R hna (ENat.natCast_toNat (Ring.ord_ne_top hna)).symm,
    Ring.ordMonoidWithZeroHom_eq_coe R hnb (ENat.natCast_toNat (Ring.ord_ne_top hnb)).symm]
  rfl

private lemma order_of_square_aux (z : Z) (hz : Order.coheight z = 1) (hj : jac q h z ≠ 0)
    (K : Type) [Field K] [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] :
    stalkOrder q h z hz (squareCoeff q h z K) = WithZero.exp
      (((Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat : ℤ) -
        (Ring.ord (Z.Os z) (delta q z)).toNat) := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible (Z.Os z)
  have hd := right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero
    (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 2 hj)) (cone_pole_dvd q h z hz hp))
  exact order_of_fraction (pow_ne_zero 2 hj) hd

/-- The fraction is nonzero and the previous discrepancy is exactly one plus
half its signed valuation. In particular the logarithm is applied away from zero. -/
theorem order_of_square_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] :
    stalkOrder q h z hz (squareCoeff q h z K) ≠ 0 ∧
    logDiscrepancy q h z = 1 +
      ((stalkOrder q h z hz (squareCoeff q h z K)).log : ℚ) / 2 := by
  rw [order_of_square_aux q h z hz (jac_ne_of_birational q h hb z) K, WithZero.log_exp]
  refine ⟨WithZero.exp_ne_zero, ?_⟩
  simp only [logDiscrepancy, Int.cast_sub, Int.cast_natCast]

section Integral
variable [IsIntegral Z]

/-- A single rational section of `canonical²`, in its generic frame. -/
def rationalSquare : Z.Fn := Z.atGen (jac q h ^ 2) / Z.atGen (delta q)

/-- Change the generic frame of the bicanonical line to the stalk frame.
This accounts for the line bundle, even when no frame extends globally. -/
theorem rationalSquare_coeff (z : Z) :
    (canonical (q ≫ πX) ^ 2).coeff z * rationalSquare q h = squareCoeff q h z Z.Fn := by
  have hn := ((reg_jac q h).pow 2 z).toFn
  have hd : Z.toFn z (delta q z) = Z.atGen (delta q) :=
    ((q ≫ base).regAt_spCoord discriminant z).toFn
  rw [Pi.pow_apply] at hn
  rw [rationalSquare, ← mul_div_assoc, ← hn, ← hd, squareCoeff, Scheme.algebraMap_fn]

/-- For any integral smooth dominant model the order of this one rational
section computes the discrepancy simultaneously at all prime divisors. -/
theorem rationalSquare_order [IsDominant q] (z : Z) (hz : Order.coheight z = 1) :
    let v := stalkOrder q h z hz ((canonical (q ≫ πX) ^ 2).coeff z * rationalSquare q h)
    v ≠ 0 ∧ logDiscrepancy q h z = 1 + (v.log : ℚ) / 2 ∧
      ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℤ) - 2 ≤ v.log := by
  dsimp only
  rw [rationalSquare_coeff, order_of_square_aux q h z hz (jac_ne_of_dominant q h z) Z.Fn,
    WithZero.log_exp]
  refine ⟨WithZero.exp_ne_zero, ?_, ?_⟩
  · simp only [logDiscrepancy, Int.cast_sub, Int.cast_natCast]
  · have ht := (cone_log_discrepancy_of_dominant q h z hz).2.2.2.1
    unfold logDiscrepancy at ht
    have hq : ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) - 2 ≤
        ((Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat : ℚ) -
        (Ring.ord (Z.Os z) (delta q z)).toNat := by linarith
    exact_mod_cast hq

end Integral

/-- The signed order is exactly -2 at every exceptional prime and zero at
all other primes on the explicit resolution. No global integrality instance
is needed to use the fraction field at each point. -/
theorem resolution_square_order (z : Index.Y) (hz : Order.coheight z = 1)
    (K : Type) [Field K] [Algebra (Index.Y.Os z) K] [IsFractionRing (Index.Y.Os z) K] :
    let v := stalkOrder Index.f Index.smooth z hz (squareCoeff Index.f Index.smooth z K)
    (z ∈ Index.F.support → v = WithZero.exp (-2 : ℤ)) ∧
    (z ∉ Index.F.support → v = WithZero.exp (0 : ℤ)) := by
  let v := stalkOrder Index.f Index.smooth z hz (squareCoeff Index.f Index.smooth z K)
  obtain ⟨hn, ha⟩ := order_of_square_of_birational Index.f Index.smooth
    Glue.birational_blowdown z hz K
  change logDiscrepancy Index.f Index.smooth z = 1 + (v.log : ℚ) / 2 at ha
  have he : WithZero.exp v.log = v := WithZero.exp_log hn
  constructor
  · intro hx
    have hp := (resolution_log_discrepancy z hz).1 hx
    have hq : (v.log : ℚ) = -2 := by linarith
    have hi : v.log = -2 := by exact_mod_cast hq
    exact he.symm.trans (congrArg WithZero.exp hi)
  · intro hx
    have hp := (resolution_log_discrepancy z hz).2 hx
    have hq : (v.log : ℚ) = 0 := by linarith
    have hi : v.log = 0 := by exact_mod_cast hq
    exact he.symm.trans (congrArg WithZero.exp hi)

/-! ## Pullback of the actual frame and location of zero-discrepancy centres -/

/-- Pull back the frame constructed on the punctured quotient, including the
square of the determinant of the cotangent comparison. The equality still
holds at ramification points of `r`. -/
theorem punctured_frame_pull (r : Z ⟶ Index.U) (e : r ≫ Index.j = q) :
    ∃ w : Index.U.Rawˣ, (canonical (Index.j ≫ πX) ^ 2).Reg w.val ∧
      Glue.disc Index.j * w.val = Glue.vol Index.j Index.smooth_U ^ 2 ∧
      jac q h ^ 2 = delta q * (r.rawMap w.val *
        Index.smooth_U.jacobian h (Glue.over_base r e) ^ 2) := by
  obtain ⟨w, hw, he⟩ := Index.quotient_frame
  refine ⟨w, hw, he, ?_⟩
  change Glue.vol q h ^ 2 = Glue.disc q * _
  rw [Glue.vol_pull r e Index.smooth_U h, mul_pow, ← map_pow, ← he, map_mul,
    Glue.disc_pull r e, mul_comm, mul_assoc]

/-- Off the vertex the normalized square has no pole on any smooth model.
Descent through an open immersion removes its unit Jacobian. -/
theorem delta_dvd_jac_sq_off_vertex (z : Z) (hu : q z ∈ Index.punctured) :
    delta q z ∣ jac q h z ^ 2 := by
  let V := q ⁻¹ᵁ Index.punctured
  let x : V.toScheme := ⟨z, hu⟩
  let r : V.toScheme ⟶ Index.U := q ∣_ Index.punctured
  have e : r ≫ Index.j = V.ι ≫ q := morphismRestrict_ι q Index.punctured
  have k : SmoothN ((V.ι ≫ q) ≫ πX) 3 := by rw [Category.assoc]; exact h.precomp V.ι
  obtain ⟨w, _, _, hw⟩ := punctured_frame_pull (V.ι ≫ q) k r e
  have hd : Glue.disc (V.ι ≫ q) x ∣ Glue.vol (V.ι ≫ q) k x ^ 2 := by
    refine ⟨(r.rawMap w.val * Index.smooth_U.jacobian k (Glue.over_base r e) ^ 2) x, ?_⟩
    exact congrFun hw x
  have ev : V.ι ≫ q = V.ι ≫ q := rfl
  have hj := (h.isUnit_jacobian k (Glue.over_base V.ι ev) (V.ι.etaleAt x)).pow 2
  rw [← Glue.disc_pull V.ι ev, Glue.vol_pull V.ι ev h k, Pi.mul_apply, mul_pow,
    Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← map_pow] at hd
  exact dvd_of_mapOs_dvd V.ι x ((hj.dvd_mul_left).mp hd)

/-- Uniform bound over the whole punctured quotient, including the smooth
points of the branch divisor. -/
theorem log_discrepancy_off_vertex (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (hu : q z ∈ Index.punctured) :
    1 ≤ logDiscrepancy q h z := by
  have hf := (cone_log_discrepancy_of_birational q h hb z hz).1
  have hle := ENat.toNat_le_toNat
    (Ring.ord_le_ord_of_dvd (delta_dvd_jac_sq_off_vertex q h z hu)) hf.ne
  have hq : ((Ring.ord (Z.Os z) (delta q z)).toNat : ℚ) ≤
      (Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat := by exact_mod_cast hle
  unfold logDiscrepancy
  linarith

/-- A prime computing zero must have centre on the vertex and the time
factor must be a unit at its generic point. -/
theorem zero_centre_of_birational (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (ha : logDiscrepancy q h z = 0) :
    q z ∈ Index.vertexIdealX.support ∧ IsUnit (timeFactor q z) := by
  constructor
  · by_contra hu
    have hle := log_discrepancy_off_vertex q h hb z hz hu
    rw [ha] at hle
    norm_num at hle
  · by_contra ht
    have hle := branch_log_discrepancy_of_birational q h hb z hz ht
    rw [ha] at hle
    norm_num at hle

open private square_dvd from ConeDiscrepancy

/-- Translating `s` by a complex constant does not change the relative volume.
If `s-c` is a nonunit, its square absorbs both uniformizer factors in the
logarithmic pole estimate for the translated coordinate. -/
theorem fixed_time_dvd (z : Z) (hz : Order.coheight z = 1) (c : ℂ)
    (hc : ¬ IsUnit ((q ≫ base).spCoord sCoord z - (q ≫ πX).spOs z c))
    (ht : IsUnit (timeFactor q z)) : delta q z ∣ jac q h z ^ 2 := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible (Z.Os z)
  let e : QuotientRing →+* Z.Os z := (Pi.evalRingHom _ z).comp (q ≫ base).spCoord
  let f := (q ≫ πX).spOs z
  let s := e sCoord
  let a := e aCoord
  let b := e bCoord
  let t := s - f (c - 1/4)
  have four : IsUnit (4 : Z.Os z) := by
    have two : IsUnit (2 : Z.Os z) := by simpa only [map_ofNat] using quotient_two_unit.map e
    convert two.mul two using 1
    norm_num
  have hd : p ∣ 1 - 4*t := by
    have hm : s - f c ∈ IsLocalRing.maximalIdeal (Z.Os z) := hc
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp,
      Ideal.mem_span_singleton] at hm
    have hu : 4 * f (1/4) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg f (show (4 : ℂ) * (1 / 4) = 1 by norm_num)
    rw [show 1 - 4*t = -4 * (s - f c) by unfold t; rw [map_sub]; linear_combination -hu]
    exact dvd_mul_of_dvd_right hm _
  have dx : cotangent.dx (q ≫ πX) z t = cotangent.dx (q ≫ πX) z s := by
    have hh := (q ≫ πX).comp_spCoord (𝟙 _) (c - 1/4)
    rw [Category.comp_id] at hh
    unfold t f
    rw [map_sub, Scheme.Hom.spOs_apply, hh, Scheme.Hom.rawMap_apply, cotangent.dx_rel,
      sub_zero]
  have hv : h.volume z ![t,a,b] = jac q h z := by
    unfold SmoothN.volume jac
    apply congrArg (h.cot.volume z)
    funext j
    fin_cases j
    · exact dx
    · rfl
    · rfl
  have hm := square_dvd h z hp four t a b
  change (1-4*t) * ((1-4*t) * (a^2+b^2) * (a^2+2*b^2)) ∣ p^2 * h.volume z ![t,a,b] ^ 2 at hm
  rw [hv, ← mul_assoc (1-4*t), ← mul_assoc (1-4*t), ← sq] at hm
  have hq : (a^2+b^2) * (a^2+2*b^2) ∣ jac q h z ^ 2 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp
    rw [← mul_assoc]
    exact dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (pow_dvd_pow_of_dvd hd 2) _) _) hm
  change e discriminant ∣ _
  rw [discriminant, map_mul, map_mul, mul_assoc]
  rw [(show IsUnit (e (signSquare .time)) from ht).mul_left_dvd]
  simpa only [signSquare, map_add, map_pow, map_mul, map_ofNat] using hq

/-- In fact a zero-computing prime cannot lie over *any* fixed complex value
of the vertex parameter, not just the ramified value `1/4`. -/
theorem zero_centre_variable_time (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (ha : logDiscrepancy q h z = 0) :
    q z ∈ Index.vertexIdealX.support ∧
      ∀ c : ℂ, IsUnit ((q ≫ base).spCoord sCoord z - (q ≫ πX).spOs z c) := by
  obtain ⟨hv, ht⟩ := zero_centre_of_birational q h hb z hz ha
  refine ⟨hv, fun c => ?_⟩
  by_contra hc
  have hf := (cone_log_discrepancy_of_birational q h hb z hz).1
  have hle := ENat.toNat_le_toNat
    (Ring.ord_le_ord_of_dvd (fixed_time_dvd q h z hz c hc ht)) hf.ne
  have hq : ((Ring.ord (Z.Os z) (delta q z)).toNat : ℚ) ≤
      (Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat := by exact_mod_cast hle
  unfold logDiscrepancy at ha
  linarith

end Divisorial
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
