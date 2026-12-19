import DengRawPatch
import DengSheetLine

/-! # Restriction to the selected boundary in a full logarithmic coframe

The map of log pairs is the identity on the underlying scheme. It gives an inclusion
from the smaller to the larger log cotangent sheaf, not a change of basis over the
boundary. In a simultaneous chart the omitted axes contribute ordinary differentials,
so that precisely their coefficients must be divisible by their local equations.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.logCotangent
open scoped Classical nonZeroDivisors

namespace Positive.Active.Deng.BlockRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000

section Diagonal
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {ι : Type*} {b : Basis ι R M} {c : Basis ι R N}
    {u : M →ₗ[R] N} {t : ι → R}

/-- The coordinate identity holds over the ring itself, even for nonunits. -/
theorem diagonal_coord (h : ∀ i, u (b i) = t i • c i) (v : M) (i : ι) :
    c.repr (u v) i = t i * b.repr v i := by
  have e : (c.coord i).comp u = t i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply]
    by_cases hj : j = i <;> simp [Basis.coord_apply, hj]
  exact DFunLike.congr_fun e v

theorem diagonal_injective (h : ∀ i, u (b i) = t i • c i) (ht : ∀ i, IsRegular (t i)) :
    Function.Injective u := by
  intro v w e
  apply b.ext_elem
  intro i
  apply (ht i).left
  dsimp only
  rw [← diagonal_coord h, ← diagonal_coord h, e]

variable [Fintype ι]

/-- Membership in the image is coordinatewise divisibility. No cancellation needed. -/
theorem diagonal_mem_range_iff (h : ∀ i, u (b i) = t i • c i) (v : N) :
    v ∈ LinearMap.range u ↔ ∀ i, t i ∣ c.repr v i := by
  constructor
  · rintro ⟨w, rfl⟩ i
    exact ⟨_, diagonal_coord h w i⟩
  · intro hv
    choose a ha using hv
    refine ⟨b.equivFun.symm a, c.ext_elem fun i ↦ ?_⟩
    rw [diagonal_coord h, ha, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Clear denominators in one coframe to test injectivity in a different one. -/
private theorem injective_from_ordinary {v : N →ₗ[R] P}
    (h : ∀ i, u (b i) = t i • c i) (ht : ∀ i, IsRegular (t i))
    (hi : Function.Injective (v.comp u)) : Function.Injective v := by
  let r := ∏ i, t i
  have hr : IsRegular r := IsRegular.prod (fun i _ ↦ ht i)
  have pre (w : N) : r • w ∈ LinearMap.range u := by
    rw [diagonal_mem_range_iff h]
    intro i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem t (Finset.mem_univ i)) _
  intro w w' e
  obtain ⟨a, ha⟩ := pre w
  obtain ⟨a', ha'⟩ := pre w'
  have he : a = a' := hi (by simp only [LinearMap.comp_apply, ha, ha', map_smul, e])
  have eq : r • w = r • w' := by rw [← ha, ← ha', he]
  apply c.ext_elem
  intro i
  apply hr.left
  have hrepr := congrArg c.repr eq
  rw [map_smul, map_smul] at hrepr
  exact DFunLike.congr_fun hrepr i

end Diagonal

variable {Y : SchFT ℂ} {D E : Set Y.X} {p : Y.X} {x : Y.ratPt} {n d m : ℕ}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "φ" => Y.π.anHolMap cxPt
local notation "ΩD" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)
local notation "ΩE" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)

/-- The actual map of logarithmic cotangent sheaves for the identity of pairs. -/
def activeToFullAlg (s : D ⊆ E) : (logCotangent Y.π D).Hom (logCotangent Y.π E) :=
  (mapOver (Category.id_comp Y.π) (show Set.MapsTo (𝟙 Y.X : Y.X ⟶ Y.X) Eᶜ Dᶜ from
    fun _ ha hb ↦ ha (s hb))).homId

/-- Analytification over the holomorphic local rings, before passing to fibres. -/
def activeToFull (s : D ⊆ E) : (ΩD).Hom (ΩE) := (φ).pullHom (activeToFullAlg s)

theorem activeToFullAlg_dx (s : D ⊆ E) (p : Y.X) (a : Y.X.Os p) :
    activeToFullAlg s p (dx Y.π D p a) = dx Y.π E p a := by
  refine (mapOver_dx (Category.id_comp Y.π)
    (show Set.MapsTo (𝟙 Y.X : Y.X ⟶ Y.X) Eᶜ Dᶜ from fun _ ha hb ↦ ha (s hb)) p a).trans ?_
  rw [Scheme.Hom.id_mapOs]
  rfl

theorem activeToFull_unit (s : D ⊆ E) (x : Y.ratPt) (a : logCotangent Y.π D x.val.support) :
    activeToFull s x ((φ).unitMod _ x a) = (φ).unitMod _ x (activeToFullAlg s x.val.support a) :=
  (φ).pullHom_unitMod (activeToFullAlg s) x a

theorem activeToFull_dx (s : D ⊆ E) (x : Y.ratPt) (a : Y.X.Os x.val.support) :
    activeToFull s x ((φ).unitMod _ x (dx Y.π D x.val.support a)) =
      (φ).unitMod _ x (dx Y.π E x.val.support a) := by
  rw [activeToFull_unit, activeToFullAlg_dx]

private theorem dx_logBasis {z : Fin m → Y.X.Os p} (hD : SNC Y.π D)
    (c : IsLogChart Y.π D p z) (i : Fin m) :
    dx Y.π D p (z i) = z i • logChartBasis hD.nc c i := by
  have h := dx_α Y.π D (logChartSection hD.nc c i)
  rwa [logChartSection_eq, ← logChartBasis_apply] at h

private theorem ordinary_dx (D : Set Y.X) (p : Y.X) (a : Y.X.Os p) :
    (inclusion Y.π D).homId p (cotangent.dx Y.π p a) = dx Y.π D p a := inclusion_dx Y.π D p a

private theorem ordinary_diag {z : Fin m → Y.X.Os p} (hD : SNC Y.π D)
    (c : IsLogChart Y.π D p z) (i : Fin m) :
    (inclusion Y.π D).homId p (cotangent.basis c.chart i) = z i • logChartBasis hD.nc c i := by
  rw [cotangent.basis_apply]
  exact (inclusion_dx Y.π D p _).trans (dx_logBasis hD c i)

/-- A coordinate is regular in the analytic local ring even when its value is zero. -/
theorem regular_an_coordinate {z : Fin m → Y.X.Os x.val.support}
    (c : Y.π.Chart x.val.support z) (i : Fin m) : IsRegular ((φ) x (z i)) := by
  let : IsDomain (HolOs x) := (c.smoothAt.hasDim_an (x := x)).isDomain_holOs
  change IsRegular (Y.π.anHolOs x (Y.π.anOs x (z i)))
  apply IsRegular.of_ne_zero
  exact fun e ↦ c.coord.anOs_ne_zero (x := x) i
    ((c.smoothAt.bijective_anHolOs (x := x)).1 (e.trans (map_zero _).symm))

private theorem ordinary_diag_an {z : Fin m → Y.X.Os x.val.support} (hD : SNC Y.π D)
    (c : IsLogChart Y.π D x.val.support z) (i : Fin m) :
    (φ).pullHom (inclusion Y.π D).homId x
      (((φ).isBC_unitMod (cotangent Y.π) x).basis (cotangent.basis c.chart) i) =
        (φ) x (z i) • logCoframe hD c i := by
  rw [IsBC.basis_apply, RingSh.Map.pullHom_unitMod]
  change (φ).unitMod _ x ((inclusion Y.π D).homId x.val.support (cotangent.basis c.chart i)) = _
  rw [ordinary_diag hD c, map_smulₛₗ, logCoframe, IsBC.basis_apply]
  rfl

/-- No compatibility of charts, or equality of the two divisors, is required. -/
theorem activeToFullAlg_injective (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E) (p : Y.X) :
    Function.Injective (activeToFullAlg s p) := by
  obtain ⟨z, c⟩ := hD.exists_logChart p rfl
  obtain ⟨w, e⟩ := hE.exists_logChart p rfl
  apply injective_from_ordinary (ordinary_diag hD c)
    (fun i ↦ isRegular_iff_mem_nonZeroDivisors.mpr (c.regular i))
  have h : (activeToFullAlg s p).comp ((inclusion Y.π D).homId p) =
      (inclusion Y.π E).homId p := by
    apply (cotangent.basis c.chart).ext
    intro i
    rw [LinearMap.comp_apply, cotangent.basis_apply]
    rw [ordinary_dx, ordinary_dx, activeToFullAlg_dx]
  rw [h]
  exact diagonal_injective (ordinary_diag hE e)
    (fun i ↦ isRegular_iff_mem_nonZeroDivisors.mpr (e.regular i))

/-- Injective on *all* analytic stalks; the induced map of fibres need not be injective. -/
theorem activeToFull_injective (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E) (x : Y.ratPt) :
    Function.Injective (activeToFull s x) := by
  obtain ⟨z, c⟩ := hD.exists_logChart x.val.support rfl
  obtain ⟨w, e⟩ := hE.exists_logChart x.val.support rfl
  apply injective_from_ordinary (ordinary_diag_an hD c) (regular_an_coordinate c.chart)
  have h : (activeToFull s x).comp ((φ).pullHom (inclusion Y.π D).homId x) =
      (φ).pullHom (inclusion Y.π E).homId x := by
    apply (((φ).isBC_unitMod (cotangent Y.π) x).basis (cotangent.basis c.chart)).ext
    intro i
    rw [LinearMap.comp_apply, IsBC.basis_apply, cotangent.basis_apply,
      RingSh.Map.pullHom_unitMod, RingSh.Map.pullHom_unitMod]
    rw [ordinary_dx, ordinary_dx]
    exact activeToFull_dx s x (z i)
  rw [h]
  exact diagonal_injective (ordinary_diag_an hE e) (regular_an_coordinate e.chart)

section Selection

private theorem boundary_radical (D : Set Y.X) (p : Y.X) :
    ((boundaryIdeal D).stalk p).radical = (boundaryIdeal D).stalk p := by
  have := reduced_boundaryIdeal D
  rw [← stalk_radical, ← vanishingIdeal_support, vanishingIdeal_support_of_reduced]

/-- A product defining a reduced divisor divides an element if every factor does. -/
private theorem full_prod_dvd {z : Fin m → Y.X.Os p} (c : IsLogChart Y.π E p z)
    {a : Y.X.Os p} (h : ∀ i, z i ∣ a) : (∏ i, z i) ∣ a := by
  rw [← Ideal.mem_span_singleton, ← c.eqn, ← boundary_radical E p, Ideal.mem_radical_iff]
  refine ⟨Fintype.card (Fin m), ?_⟩
  rw [c.eqn, Ideal.mem_span_singleton, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ h i

/-- Omitted axes, intrinsic to the active ideal and the full equations. Units are
never omitted. The set is fixed at the centre when constructing a local coframe. -/
def ordinaryAxes (D : Set Y.X) (p : Y.X) (z : Fin m → Y.X.Os p) : Set (Fin m) :=
  {i | ¬ (boundaryIdeal D).stalk p ≤ Ideal.span {z i}}

/-- The diagonal factors for a mixed coframe. -/
def axisFactor {R : Type*} [One R] (O : Set (Fin m)) (z : Fin m → R) (i : Fin m) : R :=
  if i ∈ O then z i else 1

/-- Select the active equations inside *any* full chart. Monomiality gives one
containment; reducedness of the full boundary gives the other, without a UFD choice. -/
theorem active_stalk_eq (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    {z : Fin m → Y.X.Os p} (c : IsLogChart Y.π E p z) :
    (boundaryIdeal D).stalk p = Ideal.span {∏ i, axisFactor (ordinaryAxes D p z)ᶜ z i} := by
  let O := ordinaryAxes D p z
  let g := boundarySection D p
  let a := ∏ i, axisFactor Oᶜ z i
  let q := ∏ i, axisFactor O z i
  have hg : (boundaryIdeal D).stalk p = Ideal.span {g} := (cuts_boundary hD.isCartier).stalk p
  have hi (i) : i ∈ O ↔ ¬ z i ∣ g := by
    change (¬ (boundaryIdeal D).stalk p ≤ Ideal.span {z i}) ↔ _
    rw [hg, Ideal.span_singleton_le_span_singleton]
  have he : q * a = ∏ i, z i := by
    rw [show q * a = (∏ i, axisFactor O z i) * ∏ i, axisFactor Oᶜ z i from rfl,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases h : i ∈ O <;> simp [axisFactor, h]
  have hr : IsRegular q := by
    apply IsRegular.prod
    intro i _
    unfold axisFactor
    split
    · exact isRegular_iff_mem_nonZeroDivisors.mpr (c.regular i)
    · exact isRegular_one
  change (boundaryIdeal D).stalk p = Ideal.span {a}
  apply le_antisymm
  · rw [hg, Ideal.span_singleton_le_span_singleton]
    have hd : (∏ i, z i) ∣ q * g := by
      apply full_prod_dvd c
      intro i
      by_cases h : i ∈ O
      · have hq : axisFactor O z i ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        rw [axisFactor, ite_eq_left h] at hq
        exact hq.mul_right _
      · exact (not_not.mp (mt (hi i).mpr h)).mul_left _
    rw [← he] at hd
    obtain ⟨b, hb⟩ := hd
    exact ⟨b, hr.left (hb.trans (mul_assoc _ _ _))⟩
  · rw [Ideal.span_singleton_le_iff_mem, ← boundary_radical D p, Ideal.mem_radical_iff]
    obtain ⟨r, hr⟩ := Y.X.exists_regAt g
    obtain ⟨hr, er⟩ := hr
    have hu : ∀ᶠ y in 𝓝 p, y ∉ E → IsUnit (r y) := by
      have heq := (hD.isCartier.fg.fgAt p).eventually_eq (fgAt_span_singleton hr)
        (by rw [er]; exact hg)
      filter_upwards [heq] with y hy h
      rw [← Ideal.span_singleton_eq_top, ← hy, ← not_ne_iff, ← mem_support_iff_stalk_ne_top,
        mem_support_boundaryIdeal hD.isClosed]
      exact fun e ↦ h (s e)
    obtain ⟨k, hk⟩ := c.monomial hE.nc hr hu
    rw [er] at hk
    refine ⟨∑ i, k i, ?_⟩
    rw [hg, Ideal.mem_span_singleton]
    refine hk.dvd.trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    by_cases h : k i = 0
    · simp [h]
    have hd : z i ∣ g := (dvd_pow_self _ h).trans
      ((Finset.dvd_prod_of_mem (fun j ↦ z j ^ k j) (Finset.mem_univ i)).trans hk.dvd')
    have ha : axisFactor Oᶜ z i ∣ a := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [axisFactor, ite_eq_left (show i ∈ Oᶜ from fun e ↦ (hi i).mp e hd)] at ha
    exact pow_dvd_pow_of_dvd ha _

/-- Only the omitted coordinates are translated to units in the auxiliary log chart. -/
def activeShift {R : Type*} [Add R] [One R] (O : Set (Fin m)) (z : Fin m → R) (i : Fin m) : R :=
  if i ∈ O then z i + 1 else z i

private theorem formal_shift {R A : Type} [CommRing R] [CommRing A] {f : R →+* A}
    {z : Fin m → A} (c : f.FormalChart z) (O : Set (Fin m)) :
    f.FormalChart (activeShift O z) := by
  let := f.toAlgebra
  have h : (algebraMap R A).FormalChart z := c
  refine RingHom.FormalChart.of_basis h.formallySmooth h.basis ?_
  intro i
  rw [h.basis_apply]
  by_cases hi : i ∈ O <;> simp [activeShift, hi]

/-- The hypotheses needed for fixed mixed coordinates. The equation and units are
proved below from the two boundaries, not supplied as chart data. -/
structure ActiveAxes (D : Set Y.X) (p : Y.X) (z : Fin m → Y.X.Os p) (O : Set (Fin m)) : Prop where
  eqn : (boundaryIdeal D).stalk p = Ideal.span {∏ i, axisFactor Oᶜ z i}
  unit : ∀ i ∈ O, IsUnit (z i + 1)

variable {z : Fin m → Y.X.Os p} {O : Set (Fin m)}

theorem activeAxes_of_subset (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E p z) : ActiveAxes D p z (ordinaryAxes D p z) := by
  refine ⟨active_stalk_eq s hD hE c, fun i hi ↦ ?_⟩
  have hn : ¬ IsUnit (z i) := fun h ↦ hi (by rw [Ideal.span_singleton_eq_top.mpr h]; exact le_top)
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (show (z i + 1) + -(z i) = 1 by simp)).resolve_right
    (fun h ↦ hn (by simpa using h.neg))

theorem ActiveAxes.logChart (h : ActiveAxes D p z O) (c : Y.π.Chart p z) :
    IsLogChart Y.π D p (activeShift O z) := by
  refine ⟨⟨c.fpAt, formal_shift c.formal O⟩, ?_⟩
  have hu : IsUnit (∏ i, axisFactor O (activeShift O z) i) := by
    apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
    intro i _
    by_cases hi : i ∈ O
    · simpa [axisFactor, activeShift, hi] using h.unit i hi
    · simp [axisFactor, hi]
  rw [h.eqn, ← Ideal.span_singleton_mul_right_unit hu, ← Finset.prod_mul_distrib]
  congr 2
  exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ O <;> simp [axisFactor, activeShift, hi]

end Selection

section Mixed
variable {z : Fin m → Y.X.Os p} {O : Set (Fin m)}

private theorem shift_units (h : ActiveAxes D p z O) (i : Fin m) :
    IsUnit (axisFactor O (activeShift O z) i) := by
  by_cases hi : i ∈ O
  · simpa [axisFactor, activeShift, hi] using h.unit i hi
  · simp [axisFactor, hi]

/-- Mixed basis in the algebraic stalk. The translation by `1` disappears on
multiplying the auxiliary `dlog` by its unit argument. -/
def ActiveAxes.basis (h : ActiveAxes D p z O) (hD : SNC Y.π D) (c : Y.π.Chart p z) :
    Basis (Fin m) (Y.X.Os p) (logCotangent Y.π D p) :=
  (logChartBasis hD.nc (h.logChart c)).isUnitSMul (shift_units h)

theorem ActiveAxes.basis_dx (h : ActiveAxes D p z O) (hD : SNC Y.π D) (c : Y.π.Chart p z)
    {i : Fin m} (hi : i ∈ O) : h.basis hD c i = dx Y.π D p (z i) := by
  rw [ActiveAxes.basis, Basis.isUnitSMul_apply, axisFactor, ite_eq_left hi,
    ← dx_logBasis hD (h.logChart c), activeShift, ite_eq_left hi, map_add,
    show dx Y.π D p 1 = 0 from ((family Y.π D).diff.stalk p).dx_one, add_zero]

theorem ActiveAxes.basis_keep (h : ActiveAxes D p z O) (hD : SNC Y.π D) (c : Y.π.Chart p z)
    {i : Fin m} (hi : i ∉ O) : h.basis hD c i = logChartBasis hD.nc (h.logChart c) i := by
  rw [ActiveAxes.basis, Basis.isUnitSMul_apply, axisFactor, ite_eq_right hi, one_smul]

/-- The entry is `zᵢ` for each ordinary axis and `1` for every other axis. -/
theorem activeToFullAlg_basis (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E p z) (h : ActiveAxes D p z O) (i : Fin m) :
    activeToFullAlg s p (h.basis hD c.chart i) = axisFactor O z i • logChartBasis hE.nc c i := by
  by_cases hi : i ∈ O
  · rw [h.basis_dx hD c.chart hi, activeToFullAlg_dx, dx_logBasis hE c, axisFactor, ite_eq_left hi]
  rw [h.basis_keep hD c.chart hi, axisFactor, ite_eq_right hi, one_smul]
  have e := dx_logBasis hD (h.logChart c.chart) i
  rw [show activeShift O z i = z i from ite_eq_right hi] at e
  have he := congrArg (activeToFullAlg s p) e
  rw [activeToFullAlg_dx, dx_logBasis hE c, map_smul] at he
  apply (logChartBasis hE.nc c).ext_elem
  intro j
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (c.regular i)).left
  have eq := congrArg (logChartBasis hE.nc c).repr he.symm
  rw [map_smul, map_smul] at eq
  exact DFunLike.congr_fun eq j

private theorem factor_dvd_iff {R : Type*} [CommRing R] (O : Set (Fin m)) (z v : Fin m → R) :
    (∀ i, axisFactor O z i ∣ v i) ↔ ∀ i ∈ O, z i ∣ v i := by
  refine ⟨fun h i hi ↦ by simpa [axisFactor, hi] using h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ O
  · simpa [axisFactor, hi] using h i hi
  · simp [axisFactor, hi]

theorem ActiveAxes.mem_range_alg_iff (h : ActiveAxes D p z O) (s : D ⊆ E)
    (hD : SNC Y.π D) (hE : SNC Y.π E) (c : IsLogChart Y.π E p z) (v : logCotangent Y.π E p) :
    v ∈ LinearMap.range (activeToFullAlg s p) ↔ ∀ i ∈ O, z i ∣ (logChartBasis hE.nc c).repr v i :=
  (diagonal_mem_range_iff (activeToFullAlg_basis s hD hE c h) v).trans (factor_dvd_iff _ _ _)

/-- Exact image test over the algebraic local ring, for any full chart. -/
theorem activeToFullAlg_mem_range_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E p z) (v : logCotangent Y.π E p) :
    v ∈ LinearMap.range (activeToFullAlg s p) ↔
      ∀ i ∈ ordinaryAxes D p z, z i ∣ (logChartBasis hE.nc c).repr v i :=
  (activeAxes_of_subset s hD hE c).mem_range_alg_iff s hD hE c v

variable {u : Fin m → Y.X.Os x.val.support}

/-- Base change of the mixed basis to the holomorphic local ring. -/
def ActiveAxes.coframe (h : ActiveAxes D x.val.support u O) (hD : SNC Y.π D)
    (c : Y.π.Chart x.val.support u) : Basis (Fin m) ((𝓐) x) ((ΩD) x) :=
  ((φ).isBC_unitMod (logCotangent Y.π D) x).basis (h.basis hD c)

theorem ActiveAxes.coframe_dx (h : ActiveAxes D x.val.support u O) (hD : SNC Y.π D)
    (c : Y.π.Chart x.val.support u) {i : Fin m} (hi : i ∈ O) :
    h.coframe hD c i = (φ).unitMod _ x (dx Y.π D x.val.support (u i)) := by
  rw [ActiveAxes.coframe, IsBC.basis_apply]
  exact congrArg ((φ).unitMod (logCotangent Y.π D) x) (h.basis_dx hD c hi)

theorem ActiveAxes.coframe_keep (h : ActiveAxes D x.val.support u O) (hD : SNC Y.π D)
    (c : Y.π.Chart x.val.support u) {i : Fin m} (hi : i ∉ O) :
    h.coframe hD c i = logCoframe hD (h.logChart c) i := by
  rw [ActiveAxes.coframe, IsBC.basis_apply, logCoframe, IsBC.basis_apply]
  exact congrArg ((φ).unitMod (logCotangent Y.π D) x) (h.basis_keep hD c hi)

/-- Analytic diagonal formula on stalks, including at the crossing itself. -/
theorem activeToFull_coframe (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E x.val.support u) (h : ActiveAxes D x.val.support u O) (i : Fin m) :
    activeToFull s x (h.coframe hD c.chart i) =
      axisFactor O (fun j ↦ (φ) x (u j)) i • logCoframe hE c i := by
  rw [ActiveAxes.coframe, IsBC.basis_apply, activeToFull_unit]
  refine (congrArg ((φ).unitMod (logCotangent Y.π E) x) (activeToFullAlg_basis s hD hE c h i)).trans ?_
  rw [map_smulₛₗ, logCoframe, IsBC.basis_apply]
  have e : (φ) x (axisFactor O u i) = axisFactor O (fun j ↦ (φ) x (u j)) i := by
    by_cases hi : i ∈ O <;> simp [axisFactor, hi]
  rw [e]
  rfl

theorem ActiveAxes.mem_range_iff (h : ActiveAxes D x.val.support u O) (s : D ⊆ E)
    (hD : SNC Y.π D) (hE : SNC Y.π E) (c : IsLogChart Y.π E x.val.support u) (v : (ΩE) x) :
    v ∈ LinearMap.range (activeToFull s x) ↔ ∀ i ∈ O, (φ) x (u i) ∣ (logCoframe hE c).repr v i :=
  (diagonal_mem_range_iff (activeToFull_coframe s hD hE c h) v).trans (factor_dvd_iff _ _ _)

/-- No selected chart or branch enumeration required: the active ideal determines
which full coordinates impose divisibility in the holomorphic local ring. -/
theorem activeToFull_mem_range_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E x.val.support u) (v : (ΩE) x) :
    v ∈ LinearMap.range (activeToFull s x) ↔
      ∀ i ∈ ordinaryAxes D x.val.support u, (φ) x (u i) ∣ (logCoframe hE c).repr v i :=
  (activeAxes_of_subset s hD hE c).mem_range_iff s hD hE c v

end Mixed

section Raw
variable {w : Fin m → Y.X.Raw} {O : Set (Fin m)}

/-- Keep the set of omitted coordinates fixed throughout the neighbourhood. -/
def activeFrameLocus (D E : Set Y.X) (w : Fin m → Y.X.Raw) (O : Set (Fin m)) : Set Y.ratPt :=
  {x | x ∈ logFrameLocus E w ∧ ActiveAxes D x.val.support (fun i ↦ w i x.val.support) O}

private theorem axisFactor_apply (O : Set (Fin m)) (w : Fin m → Y.X.Raw) (p : Y.X) (i : Fin m) :
    axisFactor O w i p = axisFactor O (fun j ↦ w j p) i := by
  by_cases h : i ∈ O <;> simp [axisFactor, h]

private theorem activeShift_apply (O : Set (Fin m)) (w : Fin m → Y.X.Raw) (p : Y.X) :
    (fun i ↦ activeShift O w i p) = activeShift O (fun i ↦ w i p) := by
  funext i
  by_cases h : i ∈ O <;> simp [activeShift, h]

private theorem axisFactor_regAt (O : Set (Fin m)) (hw : ∀ i, Y.X.RegAt p (w i)) (i : Fin m) :
    Y.X.RegAt p (axisFactor O w i) := by
  unfold axisFactor
  split
  · exact hw i
  · exact Y.X.regAt_one p

private theorem activeShift_regAt (O : Set (Fin m)) (hw : ∀ i, Y.X.RegAt p (w i)) (i : Fin m) :
    Y.X.RegAt p (activeShift O w i) := by
  unfold activeShift
  split
  · exact (hw i).add (Y.X.regAt_one p)
  · exact hw i

theorem activeFrameLocus_shift (hx : x ∈ activeFrameLocus D E w O) :
    x ∈ logFrameLocus D (activeShift O w) := by
  refine ⟨activeShift_regAt O hx.1.1, ?_⟩
  rw [activeShift_apply]
  exact hx.2.logChart hx.1.2.chart

/-- Openness for the fixed labels, including points where more coordinates become units. -/
theorem isOpen_activeFrameLocus (hD : SNC Y.π D) (hE : SNC Y.π E)
    (w : Fin m → Y.X.Raw) (O : Set (Fin m)) : IsOpen (activeFrameLocus D E w O) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have ht : Tendsto (fun y : Y.ratPt ↦ y.val.support) (𝓝 x) (𝓝 x.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x
  have hr : Y.X.RegAt x.val.support (∏ i, axisFactor Oᶜ w i) :=
    (Y.X.regAtSubring _).prod_mem fun i _ ↦ axisFactor_regAt Oᶜ hx.1.1 i
  have he := (hD.isCartier.fg.fgAt x.val.support).eventually_eq (fgAt_span_singleton hr)
    (by rw [Finset.prod_apply]; simp_rw [axisFactor_apply]; exact hx.2.eqn)
  have hu : ∀ᶠ p in 𝓝 x.val.support, ∀ i ∈ O, IsUnit (w i p + 1) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ O
    · exact (((hx.1.1 i).add (Y.X.regAt_one _)).eventually_isUnit (hx.2.unit i hi)).mono
        fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  filter_upwards [(isOpen_logFrameLocus hE w).mem_nhds hx.1, ht.eventually he,
    ht.eventually hu] with y hy ey uy
  refine ⟨hy, ?_, uy⟩
  rw [ey, Finset.prod_apply]
  simp_rw [axisFactor_apply]

/-- Starting with a single full raw chart, there is always a simultaneous open
chart with the same representatives and fixed choice of ordinary axes. -/
theorem activeFrameLocus_mem_nhds (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x ∈ logFrameLocus E w) :
    activeFrameLocus D E w (ordinaryAxes D x.val.support (fun i ↦ w i x.val.support)) ∈ 𝓝 x :=
  (isOpen_activeFrameLocus hD hE w _).mem_nhds ⟨hx, activeAxes_of_subset s hD hE hx.2⟩

/-- Algebraic representatives of the mixed coframe. -/
def activeBasisRaw (hD : SNC Y.π D) (w : Fin m → Y.X.Raw) (O : Set (Fin m)) (i : Fin m) :
    (logCotangent Y.π D).Raw :=
  axisFactor O (activeShift O w) i • logBasisRaw hD (activeShift O w) i

/-- Fixed analytic representatives in the *active* log bundle. -/
def activeCoframeRaw (hD : SNC Y.π D) (w : Fin m → Y.X.Raw) (O : Set (Fin m)) (i : Fin m) :
    (ΩD).Raw := (φ).unitMod (logCotangent Y.π D) |>.rawMap (activeBasisRaw hD w O i)

private theorem logBasisRaw_center' (hD : SNC Y.π D) {z : Fin m → Y.X.Os p}
    (c : IsLogChart Y.π D p z) (e : (fun i ↦ w i p) = z) (i : Fin m) :
    logBasisRaw hD w i p = logChartBasis hD.nc c i := by
  subst z
  exact logBasisRaw_apply hD w c i

theorem activeBasisRaw_apply (hD : SNC Y.π D) (hx : x ∈ activeFrameLocus D E w O) (i : Fin m) :
    activeBasisRaw hD w O i x.val.support = hx.2.basis hD hx.1.2.chart i := by
  have e := logBasisRaw_center' hD (hx.2.logChart hx.1.2.chart)
    (activeShift_apply O w x.val.support) i
  change axisFactor O (activeShift O w) i x.val.support •
    logBasisRaw hD (activeShift O w) i x.val.support = _
  rw [e, axisFactor_apply, activeShift_apply, ActiveAxes.basis, Basis.isUnitSMul_apply]

theorem activeCoframeRaw_apply (hD : SNC Y.π D) (hx : x ∈ activeFrameLocus D E w O) (i : Fin m) :
    activeCoframeRaw hD w O i x = hx.2.coframe hD hx.1.2.chart i := by
  rw [ActiveAxes.coframe, IsBC.basis_apply]
  exact congrArg ((φ).unitMod (logCotangent Y.π D) x) (activeBasisRaw_apply hD hx i)

theorem activeCoframeRaw_regOn (hD : SNC Y.π D) (E : Set Y.X) (w : Fin m → Y.X.Raw)
    (O : Set (Fin m)) (i : Fin m) :
    (ΩD).RegOn (activeFrameLocus D E w O) (activeCoframeRaw hD w O i) := by
  intro y hy
  have hs := activeFrameLocus_shift hy
  exact ((φ).unitMod (logCotangent Y.π D)).regAt ((axisFactor_regAt O hs.1 i).smul
    (logBasisRaw_regAt hD (activeShift O w) hs.1 hs.2 i))

theorem activeCoframe_freeOn (hD : SNC Y.π D) (E : Set Y.X) (w : Fin m → Y.X.Raw)
    (O : Set (Fin m)) : (ΩD).FreeOn (activeFrameLocus D E w O) (Fin m) := by
  refine ModSh.freeOn_iff_basis.mpr ⟨_, activeCoframeRaw_regOn hD E w O, fun y hy ↦ ?_⟩
  exact ⟨hy.2.coframe hD hy.1.2.chart, fun i ↦ (activeCoframeRaw_apply hD hy i).symm⟩

theorem activeCoframeRaw_dx (hD : SNC Y.π D) (hx : x ∈ activeFrameLocus D E w O)
    {i : Fin m} (hi : i ∈ O) : activeCoframeRaw hD w O i x =
      (φ).unitMod _ x (dx Y.π D x.val.support (w i x.val.support)) := by
  rw [activeCoframeRaw_apply hD hx, hx.2.coframe_dx hD hx.1.2.chart hi]

theorem activeCoframeRaw_keep (hD : SNC Y.π D) (hx : x ∈ activeFrameLocus D E w O)
    {i : Fin m} (hi : i ∉ O) :
    activeCoframeRaw hD w O i x = logCoframeRaw hD (activeShift O w) i x := by
  rw [activeCoframeRaw_apply hD hx, hx.2.coframe_keep hD hx.1.2.chart hi]
  exact (logCoframeRaw_center hD (activeShift O w) (hx.2.logChart hx.1.2.chart)
    (congrFun (activeShift_apply O w x.val.support)) i).symm

/-- Mixed-to-full diagonal formula on the raw sections, with a holomorphic germ,
not its residue in the fibre, as multiplier. -/
theorem activeToFull_raw (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x ∈ activeFrameLocus D E w O) (i : Fin m) :
    activeToFull s x (activeCoframeRaw hD w O i x) =
      axisFactor O (fun j ↦ (φ) x (w j x.val.support)) i • logCoframeRaw hE w i x := by
  rw [activeCoframeRaw_apply hD hx, logCoframeRaw_apply hE w hx.1.2]
  exact activeToFull_coframe s hD hE hx.1.2 hx.2 i

theorem activeToFull_raw_dx (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x ∈ activeFrameLocus D E w O) {i : Fin m} (hi : i ∈ O) :
    activeToFull s x (activeCoframeRaw hD w O i x) =
      (φ) x (w i x.val.support) • logCoframeRaw hE w i x := by
  rw [activeToFull_raw s hD hE hx, axisFactor, ite_eq_left hi]

theorem activeToFull_raw_keep (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x ∈ activeFrameLocus D E w O) {i : Fin m} (hi : i ∉ O) :
    activeToFull s x (activeCoframeRaw hD w O i x) = logCoframeRaw hE w i x := by
  rw [activeToFull_raw s hD hE hx, axisFactor, ite_eq_right hi, one_smul]

/-- The test uses the same fixed axes throughout the neighbourhood. -/
theorem activeToFull_raw_mem_range_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x ∈ activeFrameLocus D E w O) (v : (ΩE) x) :
    v ∈ LinearMap.range (activeToFull s x) ↔
      ∀ i ∈ O, (φ) x (w i x.val.support) ∣ (logCoframe hE hx.1.2).repr v i :=
  hx.2.mem_range_iff s hD hE hx.1.2 v

end Raw

#print axioms activeToFullAlg_injective
#print axioms activeToFull_injective
#print axioms activeAxes_of_subset
#print axioms ActiveAxes.logChart
#print axioms activeToFullAlg_mem_range_iff
#print axioms activeToFull_coframe
#print axioms activeToFull_mem_range_iff
#print axioms activeFrameLocus_mem_nhds
#print axioms activeCoframe_freeOn
#print axioms activeCoframeRaw_dx
#print axioms activeToFull_raw
#print axioms activeToFull_raw_mem_range_iff

end Positive.Active.Deng.BlockRead
