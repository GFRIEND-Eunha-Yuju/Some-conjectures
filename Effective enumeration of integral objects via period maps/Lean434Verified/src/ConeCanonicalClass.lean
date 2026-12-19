import ConeValuation
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors TensorProduct
open Index Divisorial
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
namespace CanonicalClass
open private ft_X from ConeBirational
abbrev ω := canonical (j ≫ πX)

theorem generated : ω.GloballyGenerated := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have : IsNoetherian (Sp D) := AlgebraicGeometry.IsNoetherian.mk
  have : CompactSpace U := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (punctured : Set (Sp D)))
  have h := (LineBundle.isAmple_one (X := Sp D)).pull_immersion j
  rw [map_one] at h
  obtain ⟨_,hg⟩ := (h.eventually_globallyGenerated_mul ω).exists
  simpa using hg

/-- Fix the normalized bicanonical frame, including its prescribed scale. -/
def frame : U.Rawˣ := quotient_frame.choose
lemma reg_frame : (ω ^ 2).Reg frame.val := quotient_frame.choose_spec.1
lemma frame_eq : Glue.disc j * frame.val = Glue.vol j smooth_U ^ 2 :=
  quotient_frame.choose_spec.2

local instance rawMod : Module D U.Raw := Module.compHom U.Raw j.spCoord
/-- Global sections on the big smooth open, with scalars from the quotient. -/
def sections (L : U.Line) : Submodule D U.Raw where
  carrier := {s | L.Reg s}
  zero_mem' := L.reg_zero
  add_mem' := fun hs ht => LineBundle.Reg.add hs ht
  smul_mem' := fun a _ hs => LineBundle.Reg.left_mul hs (fun z => U.regAt_𝒪.mpr (j.regAt_spCoord a z))

abbrev M := ↥(sections ω)
abbrev B := ↥(sections (ω ^ 2))
abbrev T := M ⊗[D] M
private theorem commAux (R N : Type) [CommRing R] [AddCommGroup N] [Module R N] :
    SMulCommClass R R N := inferInstance
local instance commD (N : Type) [AddCommGroup N] [Module D N] : SMulCommClass D D N := commAux D N
abbrev H := Module.Dual D (Module.Dual D T)

def scale : D →ₗ[D] B where
  toFun a := ⟨j.spCoord a * frame.val, reg_frame.left_mul (fun z => U.regAt_𝒪.mpr (j.regAt_spCoord a z))⟩
  map_add' a b := Subtype.ext (by change j.spCoord (a+b) * frame.val = _ + _; rw [map_add, add_mul])
  map_smul' a b := by
    apply Subtype.ext
    change j.spCoord (a*b) * frame.val = j.spCoord a * (j.spCoord b * frame.val)
    rw [map_mul,mul_assoc]

def trivialization : D ≃ₗ[D] B := LinearEquiv.ofBijective scale (by
  constructor
  · intro a b h
    exact ((Index.extension reg_frame (scale b).val).mp (scale b).property).unique
      (congrArg Subtype.val h) rfl
  · intro s
    obtain ⟨a,ha,-⟩ := (Index.extension reg_frame s.val).mp s.property
    exact ⟨a,Subtype.ext ha⟩)

def product : M →ₗ[D] M →ₗ[D] B := LinearMap.mk₂ D
  (fun (x y : M) => (⟨x.val * y.val, by
    change (ω ^ 2).Reg _
    rw [pow_two]
    exact LineBundle.Reg.mul x.property y.property⟩ : B))
  (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
  (fun a x y => Subtype.ext (mul_assoc (j.spCoord a) x.val y.val))
  (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
  (fun a x y => Subtype.ext (mul_left_comm x.val (j.spCoord a) y.val))

/-- The coefficient of the product relative to the normalized residue square. -/
def pairing : Module.Dual D T := by
  let f : M ⊗[D] M →ₗ[D] B := TensorProduct.lift (R := D) (R₂ := D) (σ₁₂ := RingHom.id D) product
  exact trivialization.symm.toLinearMap.comp f

lemma pairing_eq (x y : M) : j.spCoord (pairing (x ⊗ₜ[D] y)) * frame.val = x.val * y.val := by
  exact congrArg Subtype.val (trivialization.apply_symm_apply (product x y))

lemma swap (x y z : M) : pairing (x ⊗ₜ[D] y) • z = pairing (x ⊗ₜ[D] z) • y := by
  apply Subtype.ext
  change j.spCoord (pairing (x ⊗ₜ[D] y)) * z.val = j.spCoord (pairing (x ⊗ₜ[D] z)) * y.val
  apply frame.isUnit.mul_left_cancel
  rw [← mul_assoc, mul_comm frame.val, pairing_eq, ← mul_assoc, mul_comm frame.val, pairing_eq]
  exact mul_right_comm _ _ _


lemma symm_pair (x y : M) : pairing (x ⊗ₜ[D] y) = pairing (y ⊗ₜ[D] x) := by
  apply trivialization.injective
  apply Subtype.ext
  exact (pairing_eq x y).trans ((mul_comm _ _).trans (pairing_eq y x).symm)

lemma tensor_relation (s x y : M) :
    pairing (s ⊗ₜ[D] s) • (x ⊗ₜ[D] y) = pairing (x ⊗ₜ[D] y) • (s ⊗ₜ[D] s) := by
  let a := pairing (s ⊗ₜ[D] s)
  let b := pairing (s ⊗ₜ[D] x)
  let c := pairing (x ⊗ₜ[D] y)
  have e : b • y = c • s := by unfold b c; rw [symm_pair s x,swap x s y]
  exact (TensorProduct.smul_tmul' (R := D) a x y).trans <|
    (congrArg (fun t : M => t ⊗ₜ[D] y) (swap s s x)).trans <|
    (TensorProduct.smul_tmul' (R := D) b s y).symm.trans <|
    (TensorProduct.tmul_smul (R := D) b s y).symm.trans <|
    (congrArg (fun t : M => s ⊗ₜ[D] t) e).trans (TensorProduct.tmul_smul (R := D) c s s)

/-- Denominators clearing a functional against the residue pairing. -/
def den (φ : Module.Dual D T) : Ideal D where
  carrier := {a | ∃ b : D, a • φ = b • pairing}
  zero_mem' := ⟨0, LinearMap.ext fun t => (zero_mul (φ t)).trans (zero_mul (pairing t)).symm⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [add_smul,add_smul,hx,hy]⟩
  smul_mem' := by
    rintro a b ⟨x,hx⟩
    refine ⟨a*x, LinearMap.ext fun t => ?_⟩
    have he : b * φ t = x * pairing t := DFunLike.congr_fun hx t
    change a * b * φ t = a * x * pairing t
    rw [mul_assoc,he,mul_assoc]

lemma square_den (φ : Module.Dual D T) (s : M) : pairing (s ⊗ₜ[D] s) ∈ den φ := by
  refine ⟨φ (s ⊗ₜ[D] s),?_⟩
  ext x y
  have he := congrArg φ (tensor_relation s x y)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  exact he.trans (mul_comm (pairing (x ⊗ₜ[D] y)) (φ (s ⊗ₜ[D] s)))

lemma avoids (z : U) : ∃ s : M, pairing (s ⊗ₜ[D] s) ∉ (j z).asIdeal := by
  obtain ⟨t,ht,hu⟩ := generated z
  let s : M := ⟨t,ht⟩
  refine ⟨s, (Sp.raw_unit_iff _ _).mp ?_⟩
  have he := congrFun (pairing_eq s s) z
  rw [Pi.mul_apply, Pi.mul_apply, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply] at he
  apply (isUnit_map_iff (j.mapOs z) _).mp
  exact isUnit_of_mul_isUnit_left (he.symm ▸ (hu.mul hu) : IsUnit (j.mapOs z (Sp.raw (pairing (s ⊗ₜ[D] s)) (j z)) * frame.val z))

lemma rad_den (φ : Module.Dual D T) (d : D) (hd : d = Depth.u ∨ d = Depth.v) :
    d ∈ (den φ).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro P ⟨hp,hP⟩
  by_contra hn
  let x : Sp D := ⟨P,hP⟩
  have hx : x ∈ punctured := (Depth.open_iff x).mpr (by
    rcases hd with rfl|rfl
    · exact Or.inl hn
    · exact Or.inr hn)
  obtain ⟨s,hs⟩ := avoids ⟨x,hx⟩
  exact hs (hp (square_den φ s))

lemma faithful {a b : D} (h : a • pairing = b • pairing) : a = b := by
  apply (Index.hartogs (j.spCoord b) (fun z => j.regAt_spCoord b z)).unique _ rfl
  funext z
  obtain ⟨s,hs⟩ := avoids z
  have hu : IsUnit (j.spCoord (pairing (s ⊗ₜ[D] s)) z) :=
    ((Sp.raw_unit_iff _ _).mpr hs).map (j.mapOs z)
  apply hu.mul_right_cancel
  have he : a * pairing (s ⊗ₜ[D] s) = b * pairing (s ⊗ₜ[D] s) := DFunLike.congr_fun h _
  exact congrFun (by rw [← map_mul, ← map_mul,he] : j.spCoord a * j.spCoord (pairing (s ⊗ₜ[D] s)) = j.spCoord b * j.spCoord (pairing (s ⊗ₜ[D] s))) z

private lemma scalar_eq (a b c : D) (φ ψ : Module.Dual D T) (h : a • φ = b • ψ) :
    (c*a) • φ = (c*b) • ψ := by
  refine LinearMap.ext fun t => ?_
  have he : a * φ t = b * ψ t := DFunLike.congr_fun h t
  change c * a * φ t = c * b * ψ t
  rw [mul_assoc,he,mul_assoc]

/-- Every functional on the actual tensor square is a multiple of the pairing.
The two independent denominators can be cleared using depth at the vertex. -/
theorem dual_generated (φ : Module.Dual D T) : ∃! r : D, r • pairing = φ := by
  obtain ⟨n,x,hx⟩ := rad_den φ Depth.u (Or.inl rfl)
  obtain ⟨m,y,hy⟩ := rad_den φ Depth.v (Or.inr rfl)
  have cross : Depth.v^m * x = Depth.u^n * y := by
    apply faithful
    rw [← scalar_eq _ _ (Depth.v^m) _ _ hx, ← scalar_eq _ _ (Depth.u^n) _ _ hy]
    exact congrArg (fun t : D => t • φ) (mul_comm (Depth.v^m) (Depth.u^n))
  have hp := Depth.on_quotient.powers n m
  obtain ⟨r,hr,-⟩ := hp.solve cross
  have eq : r • pairing = φ := by
    apply LinearMap.ext
    intro t
    apply (mul_cancel_left_mem_nonZeroDivisors hp.left).mp
    have he : Depth.u^n * φ t = x * pairing t := DFunLike.congr_fun hx t
    change Depth.u^n * (r * pairing t) = Depth.u^n * φ t
    rw [he,hr,mul_assoc]
  exact ⟨r,eq,fun a ha => faithful (ha.trans eq.symm)⟩

/-- The residue pairing is a basis for the first dual of the tensor square. -/
def dualBasis : D ≃ₗ[D] Module.Dual D T := LinearEquiv.ofBijective
  (LinearMap.toSpanSingleton D _ pairing)
  ⟨fun _ _ h => faithful h, fun φ => (dual_generated φ).exists⟩

private def doubleDualCoord {R N : Type} [CommSemiring R] [AddCommMonoid N] [Module R N]
    (e : R ≃ₗ[R] Module.Dual R N) : Module.Dual R (Module.Dual R N) ≃ₗ[R] R :=
  e.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)

/-- The affine reflexive square, identified by evaluation on that pairing. -/
def coefficient : H ≃ₗ[D] D := doubleDualCoord (R := D) (N := T) dualBasis

lemma coefficient_apply (x : H) : coefficient x = x pairing := by
  change x ((1:D) • pairing) = x pairing
  apply congrArg x
  exact LinearMap.ext fun t => one_mul (pairing t)

def generator : H := coefficient.symm 1
lemma coefficient_generator : coefficient generator = 1 := coefficient.apply_symm_apply _

/-- The double-dual comparison to sections is the ordinary product on pure tensors. -/
def restriction : H ≃ₗ[D] B := coefficient.trans trivialization

theorem restriction_eval (s t : M) :
    (restriction (Module.Dual.eval D T (s ⊗ₜ[D] t))).val = s.val * t.val := by
  change j.spCoord (coefficient _) * frame.val = _
  rw [coefficient_apply,Module.Dual.eval_apply]
  exact pairing_eq s t

theorem restriction_generator : (restriction generator).val = frame.val := by
  change j.spCoord (coefficient generator) * frame.val = _
  rw [coefficient_generator,map_one,one_mul]

/-- The double dual is free on the specified section, even at the vertex. -/
theorem generator_basis (x : H) : ∃! a : D, a • generator = x := by
  have eq (a : D) : coefficient (a • generator) = a := by
    rw [map_smul, coefficient_generator, smul_eq_mul, mul_one]
  exact ⟨coefficient x, coefficient.injective (eq _), fun a ha => (eq a).symm.trans
    (congrArg coefficient ha)⟩

variable {Z : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3)

/-- Actual determinant pullback along the comparison with the punctured open. -/
theorem generator_pull (r : Z ⟶ U) (e : r ≫ j = q) :
    jac q h ^ 2 = delta q * (r.rawMap (restriction generator).val *
        smooth_U.jacobian h (Glue.over_base r e) ^ 2) := by
  rw [restriction_generator]
  change Glue.vol q h ^ 2 = Glue.disc q * _
  rw [Glue.vol_pull r e smooth_U h, mul_pow, ← map_pow, ← frame_eq, map_mul,
    Glue.disc_pull r e, mul_comm, mul_assoc]

/-- Pullback formula for every element of the reflexive square. -/
theorem section_pull (ξ : H) (r : Z ⟶ U) (e : r ≫ j = q) :
    q.spCoord (coefficient ξ) * jac q h ^ 2 = delta q * (r.rawMap (restriction ξ).val *
        smooth_U.jacobian h (Glue.over_base r e) ^ 2) := by
  have he : (restriction ξ).val = j.spCoord (coefficient ξ) * frame.val := rfl
  rw [generator_pull q h r e, restriction_generator, he, map_mul,
    ← Scheme.Hom.comp_spCoord, e, mul_left_comm, mul_assoc]

/-- The coefficient in the model's stalk frame, including the scalar of the
section in the affine double dual. -/
def pullCoeff (z : Z) (K : Type) [Field K] [Algebra (Z.Os z) K] (ξ : H) : K :=
  algebraMap (Z.Os z) K (q.spCoord (coefficient ξ) z) * squareCoeff q h z K

lemma pullCoeff_generator (z : Z) (K : Type) [Field K] [Algebra (Z.Os z) K] :
    pullCoeff q h z K generator = squareCoeff q h z K := by
  rw [pullCoeff, coefficient_generator, map_one, Pi.one_apply, map_one, one_mul]

/-- One rational section accounts for all stalk coefficients on an integral model. -/
theorem generic_to_stalk [IsIntegral Z] (z : Z) (ξ : H) :
    (canonical (q ≫ πX) ^ 2).coeff z *
      (Z.atGen (q.spCoord (coefficient ξ)) * rationalSquare q h) = pullCoeff q h z Z.Fn ξ := by
  rw [mul_left_comm, rationalSquare_coeff, pullCoeff, Scheme.algebraMap_fn,
    (q.regAt_spCoord (coefficient ξ) z).toFn]

open private stalk_dvr from ConeDiscrepancy

lemma order_of_unit (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] {a : Z.Os z} (ha : IsUnit a) :
    stalkOrder q h z hz (algebraMap (Z.Os z) K a) = 1 := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  change Ring.ordFrac (Z.Os z) (algebraMap (Z.Os z) K a) = 1
  rw [Ring.ordFrac_eq_ord (Z.Os z) ha.ne_zero,
    Ring.ordMonoidWithZeroHom_eq_coe (Z.Os z) (mem_nonZeroDivisors_of_ne_zero ha.ne_zero)
      (show Ring.ord (Z.Os z) a = ((0 : ℕ) : ℕ∞) by simp [ha])]
  rfl

/-- Changing to any section generating at the centre leaves the order unchanged. -/
theorem order_independent (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] (ξ : H)
    (hu : IsUnit (Sp.raw (coefficient ξ) (q z))) :
    stalkOrder q h z hz (pullCoeff q h z K ξ) = stalkOrder q h z hz (squareCoeff q h z K) := by
  have ha : IsUnit (q.spCoord (coefficient ξ) z) := hu.map (q.mapOs z)
  rw [pullCoeff, map_mul, order_of_unit q h z hz K ha, one_mul]

/-- The discrepancy of a local generator at every prime on every smooth
birational model. The last bound retains the time correction. -/
theorem log_canonical (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] (ξ : H)
    (hu : IsUnit (Sp.raw (coefficient ξ) (q z))) :
    let v := stalkOrder q h z hz (pullCoeff q h z K ξ)
    v ≠ 0 ∧ (v.log : ℚ) / 2 = logDiscrepancy q h z - 1 ∧ -2 ≤ v.log ∧
      ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℤ) - 2 ≤ v.log := by
  dsimp only
  rw [order_independent q h z hz K ξ hu]
  obtain ⟨hn,he⟩ := order_of_square_of_birational q h hb z hz K
  obtain ⟨_,_,_,ht,h0⟩ := cone_log_discrepancy_of_birational q h hb z hz
  refine ⟨hn,by linarith,?_,?_⟩
  · have hq : (-2 : ℚ) ≤ ((stalkOrder q h z hz (squareCoeff q h z K)).log : ℚ) := by linarith
    exact_mod_cast hq
  · have hq : ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) - 2 ≤
        ((stalkOrder q h z hz (squareCoeff q h z K)).log : ℚ) := by linarith
    exact_mod_cast hq

/-- The threshold is attained by an exceptional prime on the proper resolution. -/
theorem sharp : IsProper Index.f ∧ Scheme.BirationalOver Index.f (𝟙 (Sp D)) ∧
    ∃ z : Index.Y, ∃ hz : Order.coheight z = 1, z ∈ Index.F.support ∧
    logDiscrepancy Index.f Index.smooth z = 0 ∧
    ∀ (K : Type) [Field K] [Algebra (Index.Y.Os z) K] [IsFractionRing (Index.Y.Os z) K],
      stalkOrder Index.f Index.smooth z hz (pullCoeff Index.f Index.smooth z K generator) =
        WithZero.exp (-2 : ℤ) := by
  obtain ⟨z,hz,he,ha,_⟩ := resolution_zero_prime
  refine ⟨Glue.proper_blowdown, Glue.birational_blowdown, z, hz, he, ha, ?_⟩
  intro K _ _ _
  rw [pullCoeff_generator]
  exact (resolution_square_order z hz K).1 he

/-- A regular pair cuts out no point of codimension at most one. -/
private lemma regular_pair_height {A : Type} [CommRing A] {a b : A} (h : Depth.Pair a b)
    {P : Ideal A} [P.IsPrime] (hp : P.height ≤ 1) : a ∉ P ∨ b ∉ P := by
  by_cases ha : a ∈ P
  · right
    have : P.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr (Or.inr (hp.trans_lt (by simp)))
    have hm := Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
      (hp.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors h.left))
    intro hb
    obtain ⟨c,hc,he⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hm hb
    exact hc (Ideal.mem_span_singleton.mpr (h.cancel c (Ideal.mem_span_singleton.mp he)))
  · exact Or.inl ha

/-- In particular the canonical line used here sees every codimension-one
point of the actual quotient, with no normality assumption. -/
theorem big_open (x : Sp D) (hx : Order.coheight x ≤ 1) : x ∈ punctured := by
  have : x.asIdeal.IsPrime := x.isPrime
  apply (Depth.open_iff x).mpr
  apply regular_pair_height Depth.on_quotient
  exact (idealHeight_eq_coheight (CommRingCat.of D) x).trans_le hx

/-- The bound for the distinguished basis has no choice-of-generator hypothesis. -/
theorem lc_generator (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] :
    let v := stalkOrder q h z hz (pullCoeff q h z K generator)
    v ≠ 0 ∧ -2 ≤ v.log ∧ (v.log = -2 → q z ∈ vertexIdealX.support ∧
      ∀ c : ℂ, IsUnit ((q ≫ base).spCoord sCoord z - (q ≫ πX).spOs z c)) := by
  have hu : IsUnit (Sp.raw (coefficient generator) (q z)) := by
    rw [coefficient_generator, map_one, Pi.one_apply]
    exact isUnit_one
  obtain ⟨hn,he,hl,_⟩ := log_canonical q h hb z hz K generator hu
  refine ⟨hn,hl,fun hv => zero_centre_variable_time q h hb z hz ?_⟩
  rw [hv] at he
  norm_num at he
  linarith

/-- Compare a section on the original model to the ordinary determinant
pullback on any open mapping to the smooth locus. The transition of the
model's own canonical frame is retained, including its square. -/
theorem compare_open {W : Scheme.{0}} (i : W ⟶ Z) [IsOpenImmersion i]
    (r : W ⟶ U) (e : r ≫ j = i ≫ q) (k : SmoothN ((i ≫ q) ≫ πX) 3)
    (x : W) (ξ : H) (hn : jac q h (i x) ≠ 0) :
    ∃! t : Z.Os (i x),
      i.mapOs x t * (h.jacobian k (Glue.over_base i (r := i ≫ q) rfl) x)^2 =
        (r.rawMap (restriction ξ).val * smooth_U.jacobian k (Glue.over_base r e)^2) x ∧
      ∀ (K : Type) [Field K] [Algebra (Z.Os (i x)) K] [IsFractionRing (Z.Os (i x)) K],
        pullCoeff q h (i x) K ξ = algebraMap (Z.Os (i x)) K t := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt (i x)).isDomain
  have := k.smooth
  have := (((i ≫ q) ≫ πX).smoothAt x).isDomain
  have hi : Function.Bijective (i.mapOs x) := ConcreteCategory.bijective_of_isIso (i.stalkMap x)
  have ei : i ≫ q = i ≫ q := rfl
  have hu := (h.isUnit_jacobian k (Glue.over_base i ei) (i.etaleAt x)).pow 2
  have hj : jac (i ≫ q) k x ^ 2 = i.mapOs x (jac q h (i x) ^ 2) *
      (h.jacobian k (Glue.over_base i ei) x)^2 := by
    change Glue.vol (i ≫ q) k x ^ 2 = i.mapOs x (Glue.vol q h (i x) ^ 2) * _
    rw [Glue.vol_pull i ei h k, Pi.mul_apply, mul_pow, Scheme.Hom.rawMap_apply, map_pow, mul_comm]
  have hd : delta (i ≫ q) x = i.mapOs x (delta q (i x)) := congrFun (Glue.disc_pull i ei).symm x
  have hd0 : delta q (i x) ≠ 0 := by
    have hg := congrFun (generator_pull (i ≫ q) k r e) x
    rw [Pi.pow_apply, hj, Pi.mul_apply, hd] at hg
    intro hzero
    rw [hzero, map_zero, zero_mul] at hg
    exact mul_ne_zero ((map_ne_zero_iff _ hi.1).mpr (pow_ne_zero 2 hn)) hu.ne_zero hg
  obtain ⟨t,ht⟩ := hi.2 (hu.unit⁻¹.val *
    (r.rawMap (restriction ξ).val * smooth_U.jacobian k (Glue.over_base r e)^2) x)
  have ht' : i.mapOs x t * (h.jacobian k (Glue.over_base i ei) x)^2 =
      (r.rawMap (restriction ξ).val * smooth_U.jacobian k (Glue.over_base r e)^2) x := by
    rw [ht, mul_comm, ← mul_assoc, hu.mul_val_inv, one_mul]
  refine ⟨t, ⟨ht', ?_⟩, fun y hy => hi.1 (hu.mul_right_cancel (hy.1.trans ht'.symm))⟩
  intro K _ _ _
  have hc : (i ≫ q).spCoord (coefficient ξ) x = i.mapOs x (q.spCoord (coefficient ξ) (i x)) := by
    rw [Scheme.Hom.comp_spCoord, Scheme.Hom.rawMap_apply]
  have he : q.spCoord (coefficient ξ) (i x) * jac q h (i x)^2 = t * delta q (i x) := by
    have hs := congrFun (section_pull (i ≫ q) k ξ r e) x
    rw [Pi.mul_apply, Pi.pow_apply, hc, hj, Pi.mul_apply, hd, ← ht', ← mul_assoc, ← mul_assoc] at hs
    apply hi.1
    rw [map_mul, mul_comm t, map_mul]
    exact hu.mul_right_cancel hs
  rw [pullCoeff, squareCoeff, ← mul_div_assoc, ← map_mul, he, map_mul,
    mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr hd0)]

end CanonicalClass
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
