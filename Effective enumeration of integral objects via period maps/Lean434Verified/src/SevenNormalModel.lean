import SevenFull
import PositiveNNGlue

/-! # §7. Orders on normal models of the complex quotient

The determinant is formed in the cotangent module of the original stalk. A smooth
open is used only to prove the estimates; neither the open nor a comparison of
function fields is part of the definition of a discrepancy.
-/
noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre (D)
open Divisorial CanonicalPullback
open scoped nonZeroDivisors
open private ft_X from ConeBirational
open private order_of_fraction from ConeValuation
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000

variable {W : Scheme.{0}} (p : W ⟶ Sp D)

/-- A frame of the actual cotangent module at the prime, not of a resolution. -/
abbrev PrimeBasis (z : W) := Module.Basis (Fin 3) (W.Os z) (cotangent (p ≫ πX) z)

def primeJac (z : W) (b : PrimeBasis p z) : W.Os z :=
  b.det (fun j ↦ cotangent.dx (p ≫ πX) z (Glue.ordered p j z))

/-- Signed order of the rational bicanonical form, before division by the index. -/
def primeSquareOrder (z : W) (b : PrimeBasis p z) : ℤ :=
  ((Ring.ord (W.Os z) (primeJac p z b ^ 2)).toNat : ℤ) -
    (Ring.ord (W.Os z) (delta p z)).toNat

private lemma smooth_neighbourhood [LocallyOfFiniteType p] (z : W) (hs : (p ≫ πX).SmoothAt z) :
    ∃ U : W.Opens, z ∈ U ∧ Smooth ((U.ι ≫ p) ≫ πX) := by
  have := ft_X
  have : LocallyOfFinitePresentation (p ≫ πX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let U := (p ≫ πX).smoothLocus
  have hu : z ∈ U := Scheme.Hom.mem_smoothLocus.mpr hs.formal
  have hU : Smooth ((U.ι ≫ p) ≫ πX) := by
    rw [Category.assoc, ← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq U.ι (p ≫ πX)]
    exact top_unique fun x _ ↦ x.property
  exact ⟨U, hu, hU⟩

section Normal
variable [LocallyOfFiniteType p] (hb : Scheme.BirationalOver p (𝟙 (Sp D)))
  (hn : Positive.nnNormal W)
include hb hn

/-- Birationality supplies irreducibility; normal stalks supply reducedness. -/
theorem normal_model_integral : IsIntegral W := by
  have := Singularity.fibre_integral
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ πX)
  obtain ⟨a, ha⟩ := hb
  change a.iso.hom ≫ a.target.ι ≫ 𝟙 _ = a.source.ι ≫ p at ha
  rw [Category.comp_id] at ha
  have : IsOpenImmersion (a.source.ι ≫ p) := by rw [← ha]; infer_instance
  obtain ⟨t, ht⟩ := a.dense_target.nonempty
  have : Nonempty a.source.toScheme := ⟨a.iso.inv ⟨t,ht⟩⟩
  have := (a.source.ι ≫ p).isOpenEmbedding.irreducibleSpace
  have hi := (IrreducibleSpace.isIrreducible_univ a.source.toScheme).image a.source.ι
    a.source.ι.continuous.continuousOn
  rw [Set.image_univ, a.source.range_ι] at hi
  have hc := hi.closure
  rw [a.dense_source.closure_eq] at hc
  have : IrreducibleSpace W := (irreducibleSpace_def W).mpr hc
  exact Scheme.isIntegral_of_domain fun x ↦ (hn x).1

/-- The height-one local ring is a DVR and the structural map is smooth of
relative dimension three at that point, without smoothness of the model. -/
theorem normal_prime_geometry (z : W) (hz : Order.coheight z = 1) :
    letI : IsDomain (W.Os z) := (hn z).1
    IsDiscreteValuationRing (W.Os z) ∧ (p ≫ πX).SmoothAt z ∧ (p ≫ πX).rdim z = 3 := by
  have := normal_model_integral p hb hn
  have := ft_X
  have hd := normal_prime_dvr p z hz (hn z).2
  have : LocallyOfFinitePresentation (p ≫ πX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hs : (p ≫ πX).SmoothAt z := Scheme.Hom.smoothAt_iff_regular.mpr inferInstance
  obtain ⟨U, hu, hU⟩ := smooth_neighbourhood p z hs
  let w : U.toScheme := ⟨z, hu⟩
  have hb' := (U.birationalOver_of_dense p (U.isOpen.dense ⟨z,hu⟩)).trans hb
  have h := Singularity.model_threefold (U.ι ≫ p) hb'
  have e := (U.ι.etaleAt w).smoothAt.rdim_comp hs
  rw [(U.ι.etaleAt w).rdim, zero_add, ← Category.assoc, h.rdim] at e
  exact ⟨hd, hs, e.symm⟩

theorem normal_prime_basis (z : W) (hz : Order.coheight z = 1) : Nonempty (PrimeBasis p z) := by
  obtain ⟨_, hs, he⟩ := normal_prime_geometry p hb hn z hz
  have hc := hs.exists_chart
  rw [he] at hc
  obtain ⟨t, ht⟩ := hc
  exact ⟨cotangent.basis ht⟩

/-- No smooth open, model change or external DVR is used to define this order. -/
def normalSquareOrder (z : W) (hz : Order.coheight z = 1) : ℤ :=
  primeSquareOrder p z (Classical.choice (normal_prime_basis p hb hn z hz))

def normalLogDiscrepancy (z : W) (hz : Order.coheight z = 1) : ℚ :=
  1 + (normalSquareOrder p hb hn z hz : ℚ) / 2
end Normal

private lemma det_bc {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] {σ : R →+* S} {f : M → N}
    (hf : IsBC σ f) (b : Module.Basis (Fin 3) R M) (v : Fin 3 → M) :
    (hf.basis b).det (f ∘ v) = σ (b.det v) := by
  have hr (x : M) (i : Fin 3) : (hf.basis b).repr (f x) i = σ (b.repr x i) := by
    have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [← hf.basis_apply, Module.Basis.repr_self, Module.Basis.repr_self]
      by_cases he : j = i <;> simp [he]
    | zero => simp [hf.map_zero]
    | add _ _ _ _ h h' => simp [hf.map_add, h, h']
    | smul _ _ _ h => simp [hf.map_smul, h]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  exact hr (v j) i

/-- Restriction takes the germ of the ordered determinant to a unit multiple
of the smooth-model Jacobian. Only pointwise smoothness is needed upstairs. -/
theorem primeJac_restrict {V : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i] (w : V)
    (hs : (p ≫ πX).SmoothAt (i w)) (h : SmoothN ((i ≫ p) ≫ πX) 3)
    (b : PrimeBasis p (i w)) :
    Associated (jac (i ≫ p) h w) (i.mapOs w (primeJac p (i w) b)) := by
  have e : i ≫ p ≫ πX = (i ≫ p) ≫ πX := (Category.assoc ..).symm
  obtain ⟨t, ht⟩ := hs.exists_chart
  have bc : IsBC (i.mapOs w) ((cotangent.mapOver e).stalkOs w) :=
    cotangent.isBC_of_chart _ ht (e ▸ ht.precomp (i.etaleAt w))
  have ho (j : Fin 3) : Glue.ordered (i ≫ p) j = i.rawMap (Glue.ordered p j) := by
    have ha (a : QuotientRing) : ((i ≫ p) ≫ base).spCoord a =
        i.rawMap ((p ≫ base).spCoord a) := by rw [← Scheme.Hom.comp_spCoord, Category.assoc]
    fin_cases j
    · exact ha sCoord
    · exact ha aCoord
    · exact ha bCoord
  let v := fun j ↦ cotangent.dx (p ≫ πX) (i w) (Glue.ordered p j (i w))
  have ev : (fun j ↦ cotangent.dx ((i ≫ p) ≫ πX) w (Glue.ordered (i ≫ p) j w)) =
      (cotangent.mapOver e).stalkOs w ∘ v := by
    funext j
    rw [ho, Scheme.Hom.rawMap_apply]
    exact (cotangent.mapOver_dx e w _).symm
  change Associated (h.cot.volume w (fun j ↦
    cotangent.dx ((i ≫ p) ≫ πX) w (Glue.ordered (i ≫ p) j w))) (i.mapOs w (b.det v))
  rw [ev, h.cot.volume_basis (bc.basis b), det_bc]
  exact associated_unit_mul_left _ _ (h.cot.isUnit_volume_basis (bc.basis b))

private lemma dvr_ord_zero (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Ring.ord R 0 = ⊤ := by
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h := Ring.ord_mul' R (b := 0) (mem_nonZeroDivisors_of_ne_zero hb.ne_zero)
  rw [mul_zero, Ring.ord_of_irreducible hb] at h
  by_contra hn
  have he := congrArg ENat.toNat h
  rw [ENat.toNat_add (by simp) hn] at he
  simp at he

private lemma dvr_ord_equiv {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] (e : R ≃+* S) (a : R) :
    Ring.ord S (e a) = Ring.ord R a := by
  by_cases ha : a = 0
  · rw [ha, map_zero, dvr_ord_zero, dvr_ord_zero]
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hb
  have hc := hb.map e
  rw [map_mul, map_pow, Ring.ord_mul_of_isUnit_left (u.isUnit.map e),
    Ring.ord_mul_of_isUnit_left u.isUnit,
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hc.ne_zero),
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hb.ne_zero),
    Ring.ord_of_irreducible hc, Ring.ord_of_irreducible hb]

/-- Change of basis acts by a unit, even before any smoothness assumption. -/
theorem primeJac_associated (z : W) (b c : PrimeBasis p z) :
    Associated (primeJac p z b) (primeJac p z c) := by
  have e := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det c b.det)
    (fun j ↦ cotangent.dx (p ≫ πX) z (Glue.ordered p j z))
  have he : primeJac p z b = b.det c * primeJac p z c := e
  rw [he]
  exact associated_unit_mul_left _ _ (b.isUnit_det c)

open private stalk_dvr from ConeDiscrepancy

private lemma coheight_open {V : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i] (w : V) :
    Order.coheight w = Order.coheight (i w) := by
  have e := (openStalk i w).ringKrullDim
  exact WithBot.coe_injective ((ringKrullDim_stalk_eq_coheight w).symm.trans
    (e.symm.trans (ringKrullDim_stalk_eq_coheight (i w))))

section Orders
variable [LocallyOfFiniteType p] (hb : Scheme.BirationalOver p (𝟙 (Sp D)))
  (hn : Positive.nnNormal W)

/-- The integer is independent of the cotangent basis chosen at the prime. -/
theorem normalSquareOrder_eq (z : W) (hz : Order.coheight z = 1) (b : PrimeBasis p z) :
    normalSquareOrder p hb hn z hz = primeSquareOrder p z b := by
  unfold normalSquareOrder primeSquareOrder
  rw [Ring.ord_eq_of_associated (Associated.pow_pow (n := 2)
    (primeJac_associated p z (Classical.choice (normal_prime_basis p hb hn z hz)) b))]

include hb hn in
private theorem orders_restrict {V : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i] (w : V)
    (hz : Order.coheight (i w) = 1) (h : SmoothN ((i ≫ p) ≫ πX) 3)
    (b : PrimeBasis p (i w)) :
    Ring.ord (V.Os w) (jac (i ≫ p) h w ^ 2) = Ring.ord (W.Os (i w)) (primeJac p (i w) b ^ 2) ∧
    Ring.ord (V.Os w) (delta (i ≫ p) w) = Ring.ord (W.Os (i w)) (delta p (i w)) ∧
    Ring.ord (V.Os w) (timeFactor (i ≫ p) w) = Ring.ord (W.Os (i w)) (timeFactor p (i w)) := by
  have := (hn (i w)).1
  obtain ⟨hd, hs, _⟩ := normal_prime_geometry p hb hn (i w) hz
  have := h.smooth
  have := (((i ≫ p) ≫ πX).smoothAt w).isDomain
  have := stalk_dvr h w ((coheight_open i w).trans hz)
  have ho (a : W.Os (i w)) : Ring.ord (V.Os w) (i.mapOs w a) = Ring.ord (W.Os (i w)) a :=
    dvr_ord_equiv (openStalk i w) a
  have hc (a : QuotientRing) : ((i ≫ p) ≫ base).spCoord a w =
      i.mapOs w ((p ≫ base).spCoord a (i w)) := by
    rw [Category.assoc, Scheme.Hom.comp_spCoord, Scheme.Hom.rawMap_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Ring.ord_eq_of_associated (Associated.pow_pow (n := 2)
      (primeJac_restrict p i w hs h b)), ← map_pow, ho]
  · rw [delta, hc, ho]
  · rw [timeFactor, hc, ho]

/-- Any smooth open immersion gives the same discrepancy, without requiring
birationality data for that open or a comparison of fraction fields. -/
theorem normalLogDiscrepancy_restrict {V : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i]
    (w : V) (hz : Order.coheight (i w) = 1) (h : SmoothN ((i ≫ p) ≫ πX) 3) :
    normalLogDiscrepancy p hb hn (i w) hz = logDiscrepancy (i ≫ p) h w := by
  obtain ⟨b⟩ := normal_prime_basis p hb hn (i w) hz
  obtain ⟨hj, hd, _⟩ := orders_restrict p hb hn i w hz h b
  rw [normalLogDiscrepancy, normalSquareOrder_eq p hb hn _ hz b, primeSquareOrder,
    logDiscrepancy, hj, hd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- Agreement with the original formula on a globally smooth threefold. -/
theorem normalLogDiscrepancy_smooth (h : SmoothN (p ≫ πX) 3) (z : W)
    (hz : Order.coheight z = 1) :
    normalLogDiscrepancy p hb hn z hz = logDiscrepancy p h z := by
  obtain ⟨b⟩ := normal_prime_basis p hb hn z hz
  have he : Associated (jac p h z) (primeJac p z b) := by
    change Associated (h.cot.volume z (fun j ↦
      cotangent.dx (p ≫ πX) z (Glue.ordered p j z))) _
    rw [h.cot.volume_basis b]
    exact associated_unit_mul_left _ _ (h.cot.isUnit_volume_basis b)
  rw [normalLogDiscrepancy, normalSquareOrder_eq p hb hn z hz b, primeSquareOrder,
    logDiscrepancy, Ring.ord_eq_of_associated (Associated.pow_pow (n := 2) he),
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- A single comparison with the smooth locus proves finiteness of all three
orders, the time-sensitive lower bound, and identifies every zero centre. -/
theorem normal_model_bounds (z : W) (hz : Order.coheight z = 1) (b : PrimeBasis p z) :
    Ring.ord (W.Os z) (primeJac p z b ^ 2) < ⊤ ∧
    Ring.ord (W.Os z) (delta p z) < ⊤ ∧
    Ring.ord (W.Os z) (timeFactor p z) < ⊤ ∧
    ((Ring.ord (W.Os z) (timeFactor p z)).toNat : ℚ) / 2 ≤ normalLogDiscrepancy p hb hn z hz ∧
    0 ≤ normalLogDiscrepancy p hb hn z hz ∧
    (p z ∈ Index.punctured → 1 ≤ normalLogDiscrepancy p hb hn z hz) ∧
    (normalLogDiscrepancy p hb hn z hz = 0 → p z = Index.f Exceptional.η) := by
  have := normal_model_integral p hb hn
  have hs := (normal_prime_geometry p hb hn z hz).2.1
  obtain ⟨U, hu, hU⟩ := smooth_neighbourhood p z hs
  let w : U.toScheme := ⟨z, hu⟩
  have hb' := (U.birationalOver_of_dense p (U.isOpen.dense ⟨z,hu⟩)).trans hb
  have h := Singularity.model_threefold (U.ι ≫ p) hb'
  have hw : Order.coheight w = 1 := (coheight_open U.ι w).trans hz
  obtain ⟨hj,hd,ht⟩ := orders_restrict p hb hn U.ι w hz h b
  have he : normalLogDiscrepancy p hb hn z hz = logDiscrepancy (U.ι ≫ p) h w :=
    normalLogDiscrepancy_restrict p hb hn U.ι w hz h
  obtain ⟨hj',hd',ht',hl,hlc⟩ := cone_log_discrepancy_of_birational (U.ι ≫ p) h hb' w hw
  rw [he]
  rw [hj] at hj'
  rw [hd] at hd'
  rw [ht] at ht' hl
  exact ⟨hj', hd', ht', hl, hlc, log_discrepancy_off_vertex (U.ι ≫ p) h hb' w hw,
    Exceptional.zero_centre_eq (U.ι ≫ p) hb' w hw⟩

/-- This version of the criterion has no choice of open, frame or generator
in its statement. The morphism need not be proper. -/
theorem normal_log_canonical (z : W) (hz : Order.coheight z = 1) :
    0 ≤ normalLogDiscrepancy p hb hn z hz ∧
    (p z ∈ Index.punctured → 1 ≤ normalLogDiscrepancy p hb hn z hz) ∧
    (normalLogDiscrepancy p hb hn z hz = 0 → p z = Index.f Exceptional.η) := by
  obtain ⟨b⟩ := normal_prime_basis p hb hn z hz
  exact (normal_model_bounds p hb hn z hz b).2.2.2.2

/-- The actual valuation of the prime, evaluated in any presentation of its
fraction field. The domain and DVR instances are both proved, not supplied. -/
def normalStalkOrder (z : W) (hz : Order.coheight z = 1) {K : Type} [Field K]
    [Algebra (W.Os z) K] [IsFractionRing (W.Os z) K] : K →*₀ WithZero (Multiplicative ℤ) := by
  have := (hn z).1
  have := (normal_prime_geometry p hb hn z hz).1
  exact Ring.ordFrac (W.Os z)

/-- In the frame `b`, the pullback of the local reflexive square generator
is its coefficient times the squared determinant divided by the discriminant. -/
def primeLocalPull (z : W) (b : PrimeBasis p z) (K : Type) [Field K] [Algebra (W.Os z) K]
    (α : SquareStalk (p z)) : K :=
  algebraMap (W.Os z) K (p.mapOs z (CanonicalDescent.localCoeff (p z) α) * primeJac p z b ^ 2) /
    algebraMap (W.Os z) K (delta p z)

/-- Every generator and every cotangent frame give the same signed order,
measured directly on the original model rather than on a smooth open. -/
theorem normal_local_order (z : W) (hz : Order.coheight z = 1) (b : PrimeBasis p z)
    (K : Type) [Field K] [Algebra (W.Os z) K] [IsFractionRing (W.Os z) K]
    (α : SquareStalk (p z)) (hα : Submodule.span ((Sp D).Os (p z)) {α} = ⊤) :
    normalStalkOrder p hb hn z hz (primeLocalPull p z b K α) =
      WithZero.exp (normalSquareOrder p hb hn z hz) := by
  have := (hn z).1
  have := (normal_prime_geometry p hb hn z hz).1
  obtain ⟨hj,hd,_⟩ := normal_model_bounds p hb hn z hz b
  have ne (a : W.Os z) (ha : Ring.ord (W.Os z) a < ⊤) : a ≠ 0 := by
    rintro rfl
    exact ha.ne (dvr_ord_zero _)
  have hu := ((CanonicalDescent.local_generator_iff _ _).mp hα).map (p.mapOs z)
  change Ring.ordFrac (W.Os z) (primeLocalPull p z b K α) = _
  rw [primeLocalPull, order_of_fraction (mul_ne_zero hu.ne_zero (ne _ hj)) (ne _ hd),
    Ring.ord_mul_of_isUnit_left hu, normalSquareOrder_eq p hb hn z hz b]
  rfl

/-- Normal-model analogue of `CanonicalFacts.lc`, allowing generators defined
only in the stalk at the centre. -/
theorem normal_lc_local (z : W) (hz : Order.coheight z = 1) (b : PrimeBasis p z)
    (K : Type) [Field K] [Algebra (W.Os z) K] [IsFractionRing (W.Os z) K]
    (α : SquareStalk (p z)) (hα : Submodule.span ((Sp D).Os (p z)) {α} = ⊤) :
    let v := normalStalkOrder p hb hn z hz (primeLocalPull p z b K α)
    v ≠ 0 ∧ (v.log : ℚ) / 2 = normalLogDiscrepancy p hb hn z hz - 1 ∧ -2 ≤ v.log ∧
      ((Ring.ord (W.Os z) (timeFactor p z)).toNat : ℤ) - 2 ≤ v.log ∧
      (v.log = -2 → p z = Index.f Exceptional.η) := by
  dsimp only
  rw [normal_local_order p hb hn z hz b K α hα, WithZero.log_exp]
  obtain ⟨_, _, _, ht, hl, _, he⟩ := normal_model_bounds p hb hn z hz b
  unfold normalLogDiscrepancy at *
  refine ⟨WithZero.exp_ne_zero, by ring, ?_, ?_, ?_⟩
  · exact_mod_cast (show (-2 : ℚ) ≤ (normalSquareOrder p hb hn z hz : ℚ) by linarith)
  · exact_mod_cast (show ((Ring.ord (W.Os z) (timeFactor p z)).toNat : ℚ) - 2 ≤
      (normalSquareOrder p hb hn z hz : ℚ) by linarith)
  · intro hv
    apply he
    rw [hv]
    norm_num

/-- In the notation of the smooth criterion, every smooth neighbourhood and
local generator computes the intrinsic order. No map of fraction fields is needed. -/
theorem normal_order_on_open (U : W.Opens) (w : U.toScheme) (hz : Order.coheight (U.ι w) = 1)
    (h : SmoothN ((U.ι ≫ p) ≫ πX) 3) (K : Type) [Field K] [Algebra (U.toScheme.Os w) K]
    [IsFractionRing (U.toScheme.Os w) K] (α : SquareStalk ((U.ι ≫ p) w))
    (hα : Submodule.span ((Sp D).Os ((U.ι ≫ p) w)) {α} = ⊤) :
    ∃ hw : Order.coheight w = 1,
      stalkOrder (U.ι ≫ p) h w hw (localPull (U.ι ≫ p) h w K α) =
        WithZero.exp (normalSquareOrder p hb hn (U.ι w) hz) := by
  have := normal_model_integral p hb hn
  have hb' := (U.birationalOver_of_dense p (U.isOpen.dense ⟨w.val,w.property⟩)).trans hb
  have hw := (coheight_open U.ι w).trans hz
  let v := stalkOrder (U.ι ≫ p) h w hw (localPull (U.ι ≫ p) h w K α)
  obtain ⟨hv, he, _⟩ := lc_local (U.ι ≫ p) h hb' w hw K α hα
  rw [← normalLogDiscrepancy_restrict p hb hn U.ι w hz h, normalLogDiscrepancy] at he
  change (v.log : ℚ) / 2 = _ at he
  have eq : v.log = normalSquareOrder p hb hn (U.ι w) hz := by
    exact_mod_cast (show (v.log : ℚ) = (normalSquareOrder p hb hn (U.ι w) hz : ℚ) by linarith)
  exact ⟨hw, (WithZero.exp_log hv).symm.trans (congrArg WithZero.exp eq)⟩
end Orders

/-! ## The normal threefold and its explicit exceptional prime -/

/-- Affine normality of the complex quotient supplies the required stalks. -/
theorem quotient_nnNormal : Positive.nnNormal (Sp D) := by
  have := Singularity.fibre_integral
  have : IsDomain D := (Arithmetic.quotient_base_normal ℂ).1
  have : IsIntegrallyClosed D := canonical_facts.closed
  intro x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (Sp.osEquiv x).symm⟩

private lemma punctured_discrepancy (u : Index.U) :
    logDiscrepancy Index.j Index.smooth_U u = 1 := by
  obtain ⟨w, _, he⟩ := Index.quotient_frame
  have hu : IsUnit (w.val u) := w.isUnit.map (Pi.evalRingHom _ u)
  have h : jac Index.j Index.smooth_U u ^ 2 = delta Index.j u * w.val u :=
    (congrFun he u).symm
  rw [logDiscrepancy, h, Ring.ord_mul_of_isUnit_right hu, sub_self, zero_div, add_zero]

/-- On the singular threefold itself every height-one prime has order zero.
This is not deduced from a smoothness hypothesis on the threefold. -/
theorem quotient_prime_order (x : Sp D) (hx : Order.coheight x = 1) :
    normalSquareOrder (𝟙 (Sp D)) (.refl _) quotient_nnNormal x hx = 0 ∧
    normalLogDiscrepancy (𝟙 (Sp D)) (.refl _) quotient_nnNormal x hx = 1 := by
  have hs := (normal_prime_geometry (𝟙 (Sp D)) (.refl _) quotient_nnNormal x hx).2.1
  rw [Category.id_comp] at hs
  let u : Index.U := ⟨x, (Singularity.smooth_iff_off_vertex x).mp hs⟩
  have h := normalLogDiscrepancy_restrict (𝟙 (Sp D)) (.refl _) quotient_nnNormal Index.j u hx
  rw [Category.comp_id] at h
  have he : normalLogDiscrepancy (𝟙 (Sp D)) (.refl _) quotient_nnNormal x hx = 1 :=
    (h Index.smooth_U).trans (punctured_discrepancy u)
  refine ⟨?_, he⟩
  unfold normalLogDiscrepancy at he
  exact_mod_cast (show (normalSquareOrder (𝟙 (Sp D)) (.refl _) quotient_nnNormal x hx : ℚ) = 0
    by linarith)

theorem resolution_nnNormal : Positive.nnNormal Index.Y := by
  have := Index.smooth.smooth
  exact fun z ↦ ⟨((Index.f ≫ πX).smoothAt z).isDomain, normal_of_smooth (Index.f ≫ πX) z⟩

section Resolution
local instance resolutionProper : IsProper Index.f := Glue.proper_blowdown

/-- The order is `-2` at the exceptional generic point, `0` at every other
prime on the resolution. The ordinary discrepancy there is therefore `-1`. -/
theorem normal_resolution_order (z : Index.Y) (hz : Order.coheight z = 1) :
    (z = Exceptional.η →
      normalSquareOrder Index.f Glue.birational_blowdown resolution_nnNormal z hz = -2) ∧
    (z ≠ Exceptional.η →
      normalSquareOrder Index.f Glue.birational_blowdown resolution_nnNormal z hz = 0) := by
  have h := normalLogDiscrepancy_smooth Index.f Glue.birational_blowdown resolution_nnNormal
    Index.smooth z hz
  have hη := (resolution_log_discrepancy Exceptional.η Exceptional.coheight_eta).1
    Exceptional.generic_spec.mem
  unfold normalLogDiscrepancy at h
  constructor
  · rintro rfl
    exact_mod_cast (show (normalSquareOrder Index.f Glue.birational_blowdown resolution_nnNormal
      Exceptional.η hz : ℚ) = -2 by linarith)
  · intro hn
    have ho : z ∉ Index.F.support := fun hz' ↦ hn (Exceptional.unique_zero_prime.unique
      ⟨hz, (resolution_log_discrepancy z hz).1 hz'⟩ ⟨Exceptional.coheight_eta, hη⟩)
    have h1 := (resolution_log_discrepancy z hz).2 ho
    exact_mod_cast (show (normalSquareOrder Index.f Glue.birational_blowdown resolution_nnNormal
      z hz : ℚ) = 0 by linarith)

/-- Sharpness for every local generator, using the same normal-model valuation. -/
theorem normal_exceptional_sharp :
    let z := Exceptional.η
    let hz := Exceptional.coheight_eta
    normalLogDiscrepancy Index.f Glue.birational_blowdown resolution_nnNormal z hz = 0 ∧
    ∀ (b : PrimeBasis Index.f z) (K : Type) [Field K] [Algebra (Index.Y.Os z) K]
      [IsFractionRing (Index.Y.Os z) K] (α : SquareStalk (Index.f z)),
      Submodule.span ((Sp D).Os (Index.f z)) {α} = ⊤ →
      normalStalkOrder Index.f Glue.birational_blowdown resolution_nnNormal z hz
        (primeLocalPull Index.f z b K α) = WithZero.exp (-2 : ℤ) := by
  dsimp only
  have ho := (normal_resolution_order Exceptional.η Exceptional.coheight_eta).1 rfl
  constructor
  · rw [normalLogDiscrepancy, ho]; norm_num
  · intro b K _ _ _ α hα
    rw [normal_local_order Index.f Glue.birational_blowdown resolution_nnNormal _ _ b K α hα, ho]

/-- The non-klt locus for the test by *all proper normal models* is exactly
the singular locus. The reverse implication uses just the explicit divisor. -/
theorem regular_iff_klt_normal (x : Sp D) :
    IsRegularLocalRing ((Sp D).Os x) ↔
    ∀ {V : Scheme.{0}} (q : V ⟶ Sp D) [IsProper q]
      (hb : Scheme.BirationalOver q (𝟙 (Sp D))) (hn : Positive.nnNormal V)
      (z : V) (hz : Order.coheight z = 1), q z ⤳ x → 0 < normalLogDiscrepancy q hb hn z hz := by
  constructor
  · intro hr V q _ hb hn z hz hs
    have hu : q z ∈ Index.punctured :=
      hs.mem_open Index.punctured.isOpen ((Singularity.regular_local_iff x).mp hr)
    exact zero_lt_one.trans_le ((normal_log_canonical q hb hn z hz).2.1 hu)
  · intro hk
    by_contra hnr
    have h := hk Index.f Glue.birational_blowdown resolution_nnNormal Exceptional.η
      Exceptional.coheight_eta ((Exceptional.centre_iff x).mpr hnr)
    exact (ne_of_gt h) normal_exceptional_sharp.1
end Resolution

#print axioms normal_model_integral
#print axioms normal_prime_geometry
#print axioms normal_prime_basis
#print axioms primeJac_restrict
#print axioms primeJac_associated
#print axioms normalSquareOrder_eq
#print axioms normalLogDiscrepancy_restrict
#print axioms normalLogDiscrepancy_smooth
#print axioms normal_model_bounds
#print axioms normal_log_canonical
#print axioms normal_local_order
#print axioms normal_lc_local
#print axioms normal_order_on_open
#print axioms quotient_nnNormal
#print axioms quotient_prime_order
#print axioms resolution_nnNormal
#print axioms normal_resolution_order
#print axioms normal_exceptional_sharp
#print axioms regular_iff_klt_normal
end Q478.TheoremSeven
end
