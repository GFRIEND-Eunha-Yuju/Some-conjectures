import CanonicalDescent
import Mathlib.Algebra.Module.LocalizedModule.Away
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# The canonical extension and its pullback on the complex cone quotient

Use actual regular sections on the inverse images of affine basic opens.
Restriction to these opens is localization, including opens meeting the
vertex. The same comparison for the reflexive square uses its canonical
multiplication map and the normalized residue frame. Glue the resulting
trivialization over arbitrary opens and compare model orders at prime divisors.
-/
noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors TensorProduct
open Index Divisorial CanonicalClass CanonicalDescent
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
namespace CanonicalPullback
attribute [local instance] CanonicalClass.rawMod CanonicalClass.commD CanonicalDescent.baseAlg

/-- The inverse image in the smooth open of the affine basic open `D(d)`. -/
def domain (d : D) : U.Opens := U.unitOpen (j.spCoord d)

lemma mem_domain (d : D) (z : U) : z ∈ domain d ↔ d ∉ (j z).asIdeal := by
  rw [domain, (j.regAt_spCoord d z).mem_unitOpen, ← Sp.raw_unit_iff]
  exact isUnit_map_iff (j.mapOs z) _

abbrev Values (W : U.Opens) := ∀ z : W, U.Os z.val

local instance valuesMod (W : U.Opens) : Module D (Values W) :=
  Module.compHom (Values W) (RingHom.pi fun z : W => j.spOs z.val)

/-- Sections on W, with equality taken just on W. -/
def regular (L : U.Line) (W : U.Opens) : Submodule D (Values W) where
  carrier := {s | ∃ t : U.Raw, L.RegOn W t ∧ ∀ z : W, t z.val = s z}
  zero_mem' := ⟨0, L.regOn_zero _, fun _ => rfl⟩
  add_mem' := by
    rintro s t ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a+b,ha.add hb,fun z => congrArg₂ (· + ·) (ea z) (eb z)⟩
  smul_mem' := by
    rintro d s ⟨t,ht,et⟩
    exact ⟨j.spCoord d * t, ht.left_mul (fun z _ => U.regAt_𝒪.mpr (j.regAt_spCoord d z)),
      fun z => congrArg (j.spCoord d z.val * ·) (et z)⟩

def restrict (L : U.Line) (W : U.Opens) : ↥(sections L) →ₗ[D] ↥(regular L W) where
  toFun s := ⟨fun z => s.val z.val, s.val, LineBundle.Reg.regOn s.property _, fun _ => rfl⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private lemma unit_action (L : U.Line) (d : D) :
    Function.Bijective (fun s : ↥(regular L (domain d)) => d • s) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext z
    have hu : IsUnit (j.spCoord d z.val) := Scheme.isUnit_of_mem_unitOpen z.property
    exact hu.mul_left_cancel (congrFun (congrArg Subtype.val h) z)
  · intro s
    obtain ⟨t,ht,et⟩ := s.property
    let u := LineBundle.unitize (j.spCoord d)
    have hu : (1 : U.Line).RegOn (domain d) u.val := by
      intro z hz
      have hr : (1 : U.Line).RegAt z (j.spCoord d) := U.regAt_𝒪.mpr (j.regAt_spCoord d z)
      exact hr.unitize (Scheme.isUnit_of_mem_unitOpen hz)
    have hv := hu.inv.mul ht
    rw [inv_one, one_mul] at hv
    refine ⟨⟨fun z => (u⁻¹.val * t) z.val, _, hv, fun _ => rfl⟩, Subtype.ext ?_⟩
    funext z
    change j.spCoord d z.val * (u⁻¹.val * t) z.val = s.val z
    have he : u.val z.val = j.spCoord d z.val :=
      LineBundle.unitize_apply (Scheme.isUnit_of_mem_unitOpen z.property)
    rw [← he, ← Pi.mul_apply, Units.mul_inv_cancel_left, et]

open private ft_X from ConeBirational

/-- The restriction map itself exhibits the direct image on each basic
open as a localization. There is no nonvanishing hypothesis on `d`. -/
theorem restrict_localization (L : U.Line) (d : D) :
    IsLocalizedModule.Away d (restrict L (domain d)) := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have : IsNoetherian (Sp D) := AlgebraicGeometry.IsNoetherian.mk
  have : CompactSpace U := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (punctured : Set (Sp D)))
  have hd : (1 : U.Line).Reg (j.spCoord d) := fun z => U.regAt_𝒪.mpr (j.regAt_spCoord d z)
  refine IsLocalizedModule.Away.mk_of_addCommGroup (R := D) (M := ↥(sections L))
    (N := ↥(regular L (domain d))) (r := d) (f := restrict L (domain d)) ?_ ?_ ?_
  · exact (Module.End.isUnit_iff _).mpr (unit_action L d)
  · intro s
    obtain ⟨t,ht,et⟩ := s.property
    obtain ⟨n,w,hw,he⟩ := (hd.extend_simple ht).exists
    rw [one_pow, one_mul] at hw
    refine ⟨n, ⟨w,hw⟩, Subtype.ext ?_⟩
    funext z
    change j.spCoord (d^n) z.val * s.val z = w z.val
    rw [map_pow, Pi.pow_apply, he z.val z.property, et]
  · intro s hs
    obtain ⟨n,hn⟩ := hd.kill (show L.Reg s.val from s.property)
      (fun z hz => congrFun (congrArg Subtype.val hs) ⟨z,hz⟩)
    refine ⟨n, Subtype.ext ?_⟩
    change j.spCoord (d^n) * s.val = 0
    rw [map_pow,hn]

/-- The first canonical extension has local sections the localizations of M. -/
theorem canonical_direct_image (d : D) :
    IsLocalizedModule.Away d (restrict ω (domain d)) := restrict_localization ω d

/-- Comparison for the *reflexive* square, with no assumption of local
freeness of the first power at the vertex. -/
def squareMap (d : D) : H →ₗ[D] ↥(regular (ω^2) (domain d)) :=
  (restrict (ω^2) (domain d)).comp restriction.toLinearMap

theorem square_direct_image (d : D) : IsLocalizedModule.Away d (squareMap d) := by
  have := restrict_localization (ω^2) d
  exact IsLocalizedModule.of_linearEquiv_right (.powers d) (restrict (ω^2) (domain d)) restriction

/-- The comparison preserves multiplication, including its precise normalization. -/
theorem square_product (d : D) (s t : M) (z : domain d) :
    (squareMap d (Module.Dual.eval D T (s ⊗ₜ[D] t))).val z =
      (restrict ω (domain d) s).val z * (restrict ω (domain d) t).val z :=
  congrFun (restriction_eval s t) z.val

theorem square_frame (d : D) (z : domain d) :
    (squareMap d generator).val z = frame.val z.val :=
  congrFun restriction_generator z.val

/-- Actual restriction of sections between open sets. -/
def res (L : U.Line) {V W : U.Opens} (i : V ≤ W) : ↥(regular L W) →ₗ[D] ↥(regular L V) where
  toFun s := ⟨fun z => s.val ⟨z.val,i z.property⟩, by
    obtain ⟨t,ht,et⟩ := s.property
    exact ⟨t,fun _ h => ht (i h),fun z => et ⟨z.val,i z.property⟩⟩⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem res_restrict (L : U.Line) {V W : U.Opens} (i : V ≤ W) (s : ↥(sections L)) :
    res L i (restrict L W s) = restrict L V s := rfl

theorem res_square {d e : D} (i : domain e ≤ domain d) (ξ : H) :
    res (ω^2) i (squareMap d ξ) = squareMap e ξ := rfl

/-! ## Pullback of an arbitrary local generator -/

abbrev SquareStalk (x : Sp D) := (Sp D).Os x ⊗[D] H

def atCentre (x : Sp D) (ξ : H) : SquareStalk x := (1 : (Sp D).Os x) ⊗ₜ[D] ξ

lemma coeff_atCentre (x : Sp D) (ξ : H) :
    localCoeff x (atCentre x ξ) = Sp.raw (coefficient ξ) x :=
  (localCoeff_one x ξ).trans (Sp.raw_apply (coefficient ξ) x).symm

theorem generates_everywhere (x : Sp D) :
    Submodule.span ((Sp D).Os x) {atCentre x generator} = ⊤ := by
  rw [local_generator_iff, coeff_atCentre, coefficient_generator, map_one, Pi.one_apply]
  exact isUnit_one

variable {Z : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3)

/-- Coefficient in the canonical-square frame of the model. The scalar is
pulled through the genuine local homomorphism at the centre. -/
def localPull (z : Z) (K : Type) [Field K] [Algebra (Z.Os z) K]
    (α : SquareStalk (q z)) : K :=
  algebraMap (Z.Os z) K (q.mapOs z (localCoeff (q z) α)) * squareCoeff q h z K

lemma localPull_global (z : Z) (K : Type) [Field K] [Algebra (Z.Os z) K] (ξ : H) :
    localPull q h z K (atCentre (q z) ξ) = pullCoeff q h z K ξ := by
  rw [localPull, coeff_atCentre]
  rfl

theorem local_order (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] (α : SquareStalk (q z))
    (hα : Submodule.span ((Sp D).Os (q z)) {α} = ⊤) :
    stalkOrder q h z hz (localPull q h z K α) =
      stalkOrder q h z hz (pullCoeff q h z K generator) := by
  have hu := ((local_generator_iff _ _).mp hα).map (q.mapOs z)
  rw [localPull, map_mul, order_of_unit q h z hz K hu, one_mul, pullCoeff_generator]

/-- Every generator of the localized reflexive square computes the same
log discrepancy. No lift to an affine section or unit witness is required. -/
theorem lc_local (hb : Scheme.BirationalOver q (𝟙 (Sp D)))
    (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
    [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] (α : SquareStalk (q z))
    (hα : Submodule.span ((Sp D).Os (q z)) {α} = ⊤) :
    let v := stalkOrder q h z hz (localPull q h z K α)
    v ≠ 0 ∧ (v.log : ℚ) / 2 = logDiscrepancy q h z - 1 ∧ -2 ≤ v.log ∧
      ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℤ) - 2 ≤ v.log ∧
      (v.log = -2 → q z ∈ vertexIdealX.support ∧
        ∀ c : ℂ, IsUnit ((q ≫ base).spCoord sCoord z - (q ≫ πX).spOs z c)) := by
  dsimp only
  rw [local_order q h z hz K α hα]
  have hu : IsUnit (Sp.raw (coefficient generator) (q z)) := by
    rw [coefficient_generator, map_one, Pi.one_apply]
    exact isUnit_one
  obtain ⟨hn,he,hl,ht⟩ := log_canonical q h hb z hz K generator hu
  exact ⟨hn,he,hl,ht,(lc_generator q h hb z hz K).2.2⟩

/-- Every local generator gives divisor minus twice the exceptional divisor
on the explicit proper resolution, without any integrality assumption on Y. -/
theorem resolution_order (z : Index.Y) (hz : Order.coheight z = 1)
    (K : Type) [Field K] [Algebra (Index.Y.Os z) K] [IsFractionRing (Index.Y.Os z) K]
    (α : SquareStalk (Index.f z))
    (hα : Submodule.span ((Sp D).Os (Index.f z)) {α} = ⊤) :
    let v := stalkOrder Index.f Index.smooth z hz (localPull Index.f Index.smooth z K α)
    (z ∈ Index.F.support → v = WithZero.exp (-2 : ℤ)) ∧
    (z ∉ Index.F.support → v = WithZero.exp (0 : ℤ)) := by
  dsimp only
  rw [local_order Index.f Index.smooth z hz K α hα, pullCoeff_generator]
  exact resolution_square_order z hz K

/-! ## Extension across the vertex on arbitrary open subsets -/

private theorem compact_open : CompactSpace U := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have : IsNoetherian (Sp D) := AlgebraicGeometry.IsNoetherian.mk
  exact isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (punctured : Set (Sp D)))

private lemma basic_inside {V : (Sp D).Opens} {x : Sp D} (hx : x ∈ V) :
    ∃ d : D, x ∈ (Sp D).unitOpen (Sp.raw d) ∧ (Sp D).unitOpen (Sp.raw d) ≤ V := by
  obtain ⟨_,⟨d,rfl⟩,hd,hi⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := D)).isOpen_iff.mp V.isOpen x hx
  exact ⟨d,(Sp.regAt_raw d x).mem_unitOpen.mpr ((Sp.raw_unit_iff x d).mpr hd),
    fun y hy => hi ((Sp.raw_unit_iff y d).mp (Scheme.isUnit_of_mem_unitOpen hy))⟩

private lemma domain_iff (d : D) (z : U) :
    z ∈ domain d ↔ j z ∈ (Sp D).unitOpen (Sp.raw d) := by
  rw [mem_domain, (Sp.regAt_raw d _).mem_unitOpen, Sp.raw_unit_iff]

private lemma global_zero {w : (Sp D).Raw} (hw : (1 : (Sp D).Line).Reg w)
    (he : j.rawMap w = 0) : w = 0 := by
  obtain ⟨a,rfl⟩ := Sp.exists_raw w (fun z _ => (Sp D).regAt_𝒪.mp (hw z))
  have e := (Index.hartogs 0 U.regAt_zero).unique (show j.spCoord a = 0 from he) (map_zero _)
  rw [e,map_zero]

/-- Restriction is injective on functions on every open. The proof uses
only extension after clearing powers and the depth pair in the affine ring. -/
theorem open_ext {V : (Sp D).Opens} {a b : (Sp D).Raw}
    (ha : (Sp D).RegOn V a) (hb : (Sp D).RegOn V b)
    (he : ∀ z : U, j z ∈ V → j.rawMap a z = j.rawMap b z) :
    ∀ x ∈ V, a x = b x := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have := compact_open
  intro x hx
  obtain ⟨d,hd,hi⟩ := basic_inside hx
  have hr : (1 : (Sp D).Line).Reg (Sp.raw d) := fun y => (Sp.regAt_raw d y).to𝒪
  have hs : (1 : (Sp D).Line).RegOn ((Sp D).unitOpen (Sp.raw d)) (a-b) :=
    fun y hy => ((ha y (hi hy)).sub (hb y (hi hy))).to𝒪
  obtain ⟨n,w,hw,ew⟩ := (hr.extend_simple hs).exists
  rw [one_pow,one_mul] at hw
  have hj : (1 : U.Line).Reg (j.rawMap w) := fun z =>
    (((Sp D).regAt_𝒪.mp (hw (j z))).map j z).to𝒪
  have hu : (1 : U.Line).Reg (j.spCoord d) := fun z => (j.regAt_spCoord d z).to𝒪
  obtain ⟨m,hm⟩ := hu.kill hj (by
    intro z hz
    have hz' := (domain_iff d z).mp hz
    rw [Scheme.Hom.rawMap_apply,ew _ hz',Pi.sub_apply,map_mul,map_sub]
    have e : j.mapOs z (a (j z)) = j.mapOs z (b (j z)) := he z (hi hz')
    rw [e,sub_self,mul_zero])
  have hzero : Sp.raw d ^ m * w = 0 := by
    apply global_zero
    · have h' := (hr.pow m).mul hw
      rw [one_pow,one_mul] at h'
      exact h'
    · rw [map_mul,map_pow]
      exact hm
  have e := congrFun hzero x
  rw [Pi.mul_apply, Pi.pow_apply, ew x hd, Pi.sub_apply, Pi.zero_apply] at e
  have hx' := (Sp.regAt_raw d x).mem_unitOpen.mp hd
  exact sub_eq_zero.mp ((hx'.pow n).mul_left_cancel
    (((hx'.pow m).mul_left_cancel (e.trans (mul_zero _).symm)).trans (mul_zero _).symm))

private lemma local_expression {V : (Sp D).Opens} {s : U.Raw}
    (hs : (ω^2).RegOn (j ⁻¹ᵁ V) s) (x : V) :
    ∃ (W : (Sp D).Opens) (a : (Sp D).Raw), x.val ∈ W ∧ W ≤ V ∧ (Sp D).RegOn W a ∧
      ∀ z : U, j z ∈ W → j.rawMap a z * frame.val z = s z := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have := compact_open
  obtain ⟨d,hd,hi⟩ := basic_inside x.property
  let W := (Sp D).unitOpen (Sp.raw d)
  have hr : (1 : U.Line).Reg (j.spCoord d) := fun z => (j.regAt_spCoord d z).to𝒪
  have ht : (ω^2).RegOn (domain d) s := fun z hz => hs (hi ((domain_iff d z).mp hz))
  obtain ⟨n,w,hw,ew⟩ := (hr.extend_simple ht).exists
  rw [one_pow,one_mul] at hw
  obtain ⟨c,hc,_⟩ := (Index.extension reg_frame w).mp hw
  let u := LineBundle.unitize (Sp.raw d)
  have hu : (1 : (Sp D).Line).RegOn W u.val := by
    intro y hy
    have h : (1 : (Sp D).Line).RegAt y (Sp.raw d) := (Sp.regAt_raw d y).to𝒪
    exact h.unitize (Scheme.isUnit_of_mem_unitOpen hy)
  let a := (u⁻¹.val)^n * Sp.raw c
  refine ⟨W,a,hd,hi,?_,?_⟩
  · have hh : (1 : (Sp D).Line).Reg (Sp.raw c) := fun y => (Sp.regAt_raw c y).to𝒪
    have h := (hu.inv.pow n).mul (hh.regOn W)
    rw [inv_one,one_pow,one_mul] at h
    exact fun y hy => (Sp D).regAt_𝒪.mp (h hy)
  · intro z hz
    have hdom := (domain_iff d z).mpr hz
    have hu' : u.val (j z) = Sp.raw d (j z) :=
      LineBundle.unitize_apply (Scheme.isUnit_of_mem_unitOpen hz)
    have he : (j.rawMap u.val) z = j.spCoord d z := congrArg (j.mapOs z) hu'
    have hmul : (j.rawMap u⁻¹.val) z * j.spCoord d z = 1 := by
      rw [← he, ← Pi.mul_apply, ← map_mul, Units.inv_mul, map_one, Pi.one_apply]
    have hc' := congrFun hc z
    rw [Pi.mul_apply,ew z hdom] at hc'
    unfold a
    rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, mul_assoc]
    change _ * (j.spCoord c z * frame.val z) = _
    rw [hc', ← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]

private lemma frame_unit (z : U) : IsUnit (frame.val z) :=
  frame.isUnit.map (Pi.evalRingHom (fun x : U => U.Os x) z)

/-- Glue the coefficients on principal opens using uniqueness on overlaps. -/
private lemma glue_coeff {V : (Sp D).Opens} {s : U.Raw}
    (hs : (ω^2).RegOn (j ⁻¹ᵁ V) s) :
    ∃ a : (Sp D).Raw, (Sp D).RegOn V a ∧
      ∀ z : U, j z ∈ V → j.rawMap a z * frame.val z = s z := by
  classical
  choose W b hx hi hb he using local_expression hs
  have agree (x y : V) : ∀ z ∈ W x ⊓ W y, b x z = b y z := by
    apply open_ext (V := W x ⊓ W y) (fun z hz => hb x z hz.1) (fun z hz => hb y z hz.2)
    intro z hz
    exact (frame_unit z).mul_right_cancel
      ((he x z hz.1).trans (he y z hz.2).symm)
  let a : (Sp D).Raw := fun x => if h : x ∈ V then b ⟨x,h⟩ x else 0
  have eq (y : Sp D) (hy : y ∈ V) : a y = b ⟨y,hy⟩ y := by simp [a, hy]
  refine ⟨a,?_,?_⟩
  · intro y hy
    let x : V := ⟨y,hy⟩
    apply (hb x y (hx x)).congr
    refine Filter.mem_of_superset ((W x).isOpen.mem_nhds (hx x)) ?_
    intro z hz
    have hz' := hi x hz
    exact (agree x ⟨z,hz'⟩ z ⟨hz, hx _⟩).trans (eq z hz').symm
  · intro z hz
    have e : j.rawMap a z = j.rawMap (b ⟨j z,hz⟩) z := congrArg (j.mapOs z) (eq _ hz)
    rw [e]
    exact he _ z (hx _)

/-- Arbitrary-open descent of the normalized bicanonical section. This
uses the scheme's actual section ring, including over the singular locus. -/
theorem bicanonical_extension (V : (Sp D).Opens) (s : U.Raw) :
    (ω^2).RegOn (j ⁻¹ᵁ V) s ↔ ∃! a : Γ(Sp D,V), ∀ z : U, ∀ hz : j z ∈ V,
      j.mapOs z ((Sp D).germOs V (j z) hz a) * frame.val z = s z := by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := glue_coeff hs
    obtain ⟨a,ha⟩ := Scheme.RegOn.exists_section (U := V) ht
    refine ⟨a,fun z hz => ?_,?_⟩
    · rw [ha]; exact he z hz
    · intro b hb
      apply (Sp D).germOs_ext
      intro x hx
      rw [ha, ← (Sp D).rawOf_apply b hx]
      refine open_ext ((Sp D).regOn_rawOf V b) ht ?_ x hx
      intro z hz
      apply (frame_unit z).mul_right_cancel
      rw [Scheme.Hom.rawMap_apply,(Sp D).rawOf_apply b hz, hb z hz, he z hz]
  · rintro ⟨a,ha,_⟩ z hz
    have hp := (reg_frame z).left_mul
      ((((Sp D).regOn_rawOf V a (j z) hz).map j z).to𝒪)
    apply hp.congr
    refine Filter.mem_of_superset ((j ⁻¹ᵁ V).isOpen.mem_nhds hz) ?_
    intro u hu
    change j.mapOs u ((Sp D).rawOf V a (j u)) * frame.val u = s u
    rw [(Sp D).rawOf_apply a hu, ha u hu]

/-! ## The normalized trivialization commutes with restriction -/

/-- The action on actual stalk values is given by pullback of germs. -/
local instance openValues (V : (Sp D).Opens) :
    Module Γ(Sp D,V) (Values (j ⁻¹ᵁ V)) :=
  Module.compHom _ (RingHom.pi fun z : (j ⁻¹ᵁ V) =>
    (j.mapOs z.val).comp ((Sp D).germOs V (j z.val) z.property))

/-- The same regular sections as `regular`, over the full section ring of V. -/
def onOpen (L : U.Line) (V : (Sp D).Opens) :
    Submodule Γ(Sp D,V) (Values (j ⁻¹ᵁ V)) where
  carrier := (regular L (j ⁻¹ᵁ V)).carrier
  zero_mem' := (regular L (j ⁻¹ᵁ V)).zero_mem
  add_mem' := (regular L (j ⁻¹ᵁ V)).add_mem
  smul_mem' := by
    rintro a s ⟨t,ht,et⟩
    refine ⟨j.rawMap ((Sp D).rawOf V a) * t,
      ht.left_mul (fun z hz => (((Sp D).regOn_rawOf V a (j z) hz).map j z).to𝒪),?_⟩
    intro z
    rw [Pi.mul_apply,Scheme.Hom.rawMap_apply,(Sp D).rawOf_apply a z.property,et]
    rfl

abbrev Squares (V : (Sp D).Opens) := ↥(onOpen (ω^2) V)

def frameOn (V : (Sp D).Opens) : Squares V :=
  ⟨fun z => frame.val z.val, frame.val, reg_frame.regOn _, fun _ => rfl⟩

def frameMap (V : (Sp D).Opens) : Γ(Sp D,V) →ₗ[Γ(Sp D,V)] Squares V :=
  LinearMap.toSpanSingleton Γ(Sp D,V) (Squares V) (frameOn V)

theorem frameMap_bijective (V : (Sp D).Opens) : Function.Bijective (frameMap V) := by
  constructor
  · intro a b eq
    apply (Sp D).germOs_ext
    intro x hx
    rw [← (Sp D).rawOf_apply a hx, ← (Sp D).rawOf_apply b hx]
    refine open_ext ((Sp D).regOn_rawOf V a) ((Sp D).regOn_rawOf V b) ?_ x hx
    intro z hz
    rw [Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply,
      (Sp D).rawOf_apply a hz,(Sp D).rawOf_apply b hz]
    exact (frame_unit z).mul_right_cancel (congrFun (congrArg Subtype.val eq) ⟨z,hz⟩)
  · intro s
    obtain ⟨t,ht,et⟩ := s.property
    obtain ⟨a,ha,_⟩ := (bicanonical_extension V t).mp ht
    exact ⟨a,Subtype.ext (funext fun z => (ha _ z.property).trans (et z))⟩

/-- On all opens, the direct image of the square is free of rank one. -/
def frameEquiv (V : (Sp D).Opens) : Γ(Sp D,V) ≃ₗ[Γ(Sp D,V)] Squares V :=
  LinearEquiv.ofBijective (frameMap V) (frameMap_bijective V)

lemma frameEquiv_apply {V : (Sp D).Opens} (a : Γ(Sp D,V)) (z : U) (hz : j z ∈ V) :
    (frameEquiv V a).val ⟨z,hz⟩ = j.mapOs z ((Sp D).germOs V (j z) hz a) * frame.val z := rfl

def restrictOpen {V W : (Sp D).Opens} (i : V ⟶ W) (s : Squares W) : Squares V :=
  res (ω^2) (V := j ⁻¹ᵁ V) (W := j ⁻¹ᵁ W) (fun _ hz => i.le hz) s

theorem frameEquiv_res {V W : (Sp D).Opens} (i : V ⟶ W) (a : Γ(Sp D,W)) :
    restrictOpen i (frameEquiv W a) = frameEquiv V ((Sp D).presheaf.map i.op a) := by
  apply Subtype.ext
  funext z
  have hz : j z.val ∈ V := z.property
  exact congrArg (fun t => j.mapOs z.val t * frame.val z.val)
    ((Sp D).germOs_res i (j z.val) hz a).symm

/-- Germ of a genuine open section in the localized double dual. -/
def sectionGerm {V : (Sp D).Opens} (s : Squares V) (x : Sp D) (hx : x ∈ V) : SquareStalk x :=
  (localCoeff x).symm ((Sp D).germOs V x hx ((frameEquiv V).symm s))

lemma coeff_sectionGerm {V : (Sp D).Opens} (s : Squares V) (x : Sp D) (hx : x ∈ V) :
    localCoeff x (sectionGerm s x hx) = (Sp D).germOs V x hx ((frameEquiv V).symm s) :=
  (localCoeff x).apply_symm_apply _

theorem sectionGerm_res {W V : (Sp D).Opens} (i : V ⟶ W) (s : Squares W)
    (x : Sp D) (hx : x ∈ V) : sectionGerm (restrictOpen i s) x hx = sectionGerm s x (i.le hx) := by
  obtain ⟨a,rfl⟩ := (frameEquiv W).surjective s
  apply (localCoeff x).injective
  rw [coeff_sectionGerm, coeff_sectionGerm, frameEquiv_res, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, (Sp D).germOs_res]

/-- Compatibility with evaluation in the canonical square on the big open. -/
theorem sectionGerm_eval {V : (Sp D).Opens} (s : Squares V) (z : U) (hz : j z ∈ V) :
    j.mapOs z (localCoeff (j z) (sectionGerm s (j z) hz)) * frame.val z = s.val ⟨z,hz⟩ := by
  rw [coeff_sectionGerm, ← frameEquiv_apply, LinearEquiv.apply_symm_apply]

/-- In particular the normalized frame has the germ of the actual affine generator. -/
theorem sectionGerm_frame (V : (Sp D).Opens) (x : Sp D) (hx : x ∈ V) :
    sectionGerm (frameOn V) x hx = atCentre x generator := by
  have he : frameEquiv V 1 = frameOn V := LinearMap.toSpanSingleton_apply_one _ _ _
  apply (localCoeff x).injective
  rw [← he,coeff_sectionGerm,LinearEquiv.symm_apply_apply,map_one,
    coeff_atCentre,coefficient_generator,map_one,Pi.one_apply]

end CanonicalPullback
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
