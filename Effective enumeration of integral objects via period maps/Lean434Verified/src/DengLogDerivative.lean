import DengHiggsPull
import DengWeightHiggsChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LogCotangent
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
import OAI.NumberTheory.Transcendence.Geo.An.Sheaf

/-! # Deng (6.4): the logarithmic differential in local equations

Use the divisorial log structures and the actual `logCotangent.mapOver`. In full log
charts (including the unit coordinates), `p* xᵢ = uᵢ ∏ zⱼ ^ eᵢⱼ` gives the column
`eᵢⱼ + uᵢ⁻¹ zⱼ ∂ⱼuᵢ`. Only the unit is inverted, even at a crossing.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.logCotangent
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

section Charts
variable {k : Type} [Field k] {Y : Scheme.{0}} {τ : Y ⟶ Sp k} {E : Set Y} {y : Y}
  {J : Type} [Fintype J] {z : J → Y.Os y}

/-- Lift the local equations to the divisorial monoid using the log chart. -/
def logChartSection (hE : NC τ E) (c : IsLogChart τ E y z) : J → MonoidAt E y :=
  (c.freeGenerators hE).choose

theorem logChartSection_eq (hE : NC τ E) (c : IsLogChart τ E y z) (j : J) :
    α E y (logChartSection hE c j) = z j :=
  (c.freeGenerators hE).choose_spec.2 j

private theorem chartOfSection (hE : NC τ E) (c : IsLogChart τ E y z) :
    IsLogChart τ E y (α E y ∘ logChartSection hE c) := by
  rw [show α E y ∘ logChartSection hE c = z from funext (logChartSection_eq hE c)]
  exact c

/-- The basis of the algebraic log cotangent stalk, not an abstract free factor. -/
def logChartBasis (hE : NC τ E) (c : IsLogChart τ E y z) :
    Module.Basis J (Y.Os y) (logCotangent τ E y) :=
  (exists_basis hE (logChartSection hE c) (chartOfSection hE c)).choose

theorem logChartBasis_apply (hE : NC τ E) (c : IsLogChart τ E y z) (j : J) :
    logChartBasis hE c j = dlog τ E y (logChartSection hE c j) :=
  (exists_basis hE (logChartSection hE c) (chartOfSection hE c)).choose_spec j

/-- In the log coframe the ordinary differential has coordinate `zⱼ ∂ⱼa`. -/
theorem logChartBasis_coord_dx (hE : NC τ E) (c : IsLogChart τ E y z) (a : Y.Os y) (j : J) :
    (logChartBasis hE c).coord j (dx τ E y a) =
      z j * (cotangent.basis c.chart).coord j (cotangent.dx τ y a) := by
  classical
  let F : cotangent τ y →ₗ[Y.Os y] logCotangent τ E y := (inclusion τ E).homId y
  have hF (v : Y.Os y) : F (cotangent.dx τ y v) = dx τ E y v := inclusion_dx τ E y v
  have h : ((logChartBasis hE c).coord j).comp F = z j • (cotangent.basis c.chart).coord j := by
    apply (cotangent.basis c.chart).ext
    intro i
    have hi := dx_α τ E (logChartSection hE c i)
    rw [logChartSection_eq, ← logChartBasis_apply] at hi
    rw [LinearMap.comp_apply, LinearMap.smul_apply, cotangent.basis_apply, hF, hi, map_smul,
      ← cotangent.basis_apply c.chart i]
    by_cases h : i = j <;> simp [Module.Basis.coord_apply, h]
  rw [← hF, ← LinearMap.comp_apply, h, LinearMap.smul_apply, smul_eq_mul]

/-- Differentiate a factorisation in the local ring. Equality lifts to the monoid
because the divisorial log structure is a submonoid of the ring. -/
theorem dlog_local_equation (hE : NC τ E) (c : IsLogChart τ E y z) (m : MonoidAt E y)
    (u : (Y.Os y)ˣ) (e : J → ℕ) (he : α E y m = ↑u * ∏ j, z j ^ e j) :
    dlog τ E y m = (↑(u⁻¹) : Y.Os y) • dx τ E y u +
      ∑ j, (e j : Y.Os y) • logChartBasis hE c j := by
  let L : (boundaryStalk E y).IsLog := (LogSch.divisorial Y Eᶜ).isLog y
  have hl : α E y (L.unit u) = ↑u := L.α_unit u
  have hm : m = L.unit u * ∏ j, logChartSection hE c j ^ e j := by
    apply Subtype.ext
    change α E y m = α E y (L.unit u * ∏ j, logChartSection hE c j ^ e j)
    simp only [he, map_mul, hl, map_prod, map_pow, logChartSection_eq]
  have hu := dx_α τ E (L.unit u)
  rw [hl] at hu
  let B := (family τ E).diff.stalk y
  let δ : MonoidAt E y →* Multiplicative (logCotangent τ E y) :=
    { toFun := fun t ↦ Multiplicative.ofAdd (dlog τ E y t)
      map_one' := B.dlog_one
      map_mul' := fun a b ↦ B.dlog_mul a b }
  rw [hm, hu, ← mul_smul, Units.inv_mul, one_smul]
  change (δ (L.unit u * ∏ j, logChartSection hE c j ^ e j)).toAdd = _
  simp only [map_mul, toAdd_mul, map_prod, toAdd_prod, map_pow, toAdd_pow,
    Nat.cast_smul_eq_nsmul, logChartBasis_apply]
  rfl
end Charts

section Pullback
variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : X ⟶ Sp k} {τ : Y ⟶ Sp k}
  {p : Y ⟶ X} {D : Set X} {E : Set Y} {y : Y} {I J : Type} [Fintype I] [Fintype J]
  {x : I → X.Os (p y)} {z : J → Y.Os y}

/-- Columns are the pullbacks of the downstairs basis covectors. -/
def logPullMatrix (w : p ≫ π = τ) (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D) (hE : NC τ E)
    (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z) : Matrix J I (Y.Os y) :=
  Matrix.of fun j i ↦ (logChartBasis hE c).coord j
    ((mapOver w s).stalkOs y (logChartBasis hD b i))

/-- The full pullback of a basis form, including its regular summand. -/
theorem logPull_dlog (w : p ≫ π = τ) (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D) (hE : NC τ E)
    (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z) (i : I)
    (u : (Y.Os y)ˣ) (e : J → ℕ) (he : p.mapOs y (x i) = ↑u * ∏ j, z j ^ e j) :
    (mapOver w s).stalkOs y (logChartBasis hD b i) =
      (↑(u⁻¹) : Y.Os y) • dx τ E y u + ∑ j, (e j : Y.Os y) • logChartBasis hE c j := by
  rw [logChartBasis_apply]
  refine (((familyMap w s).allows y).omegaMap_dlog (logChartSection hD b i)).trans ?_
  apply dlog_local_equation hE c _ u e
  exact ((LogSch.divisorialMap p s).log.stalk y).comm (logChartSection hD b i) |>.trans
    ((congrArg (p.mapOs y) (logChartSection_eq hD b i)).trans he)

/-- The logarithmic Jacobian entry computed from a single actual local equation. -/
theorem logPullMatrix_entry (w : p ≫ π = τ) (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D)
    (hE : NC τ E) (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z) (i : I)
    (u : (Y.Os y)ˣ) (e : J → ℕ) (he : p.mapOs y (x i) = ↑u * ∏ j, z j ^ e j) (j : J) :
    logPullMatrix w s hD hE b c j i = (e j : Y.Os y) +
      ↑(u⁻¹) * (z j * (cotangent.basis c.chart).coord j (cotangent.dx τ y u)) := by
  classical
  rw [logPullMatrix, Matrix.of_apply, logPull_dlog w s hD hE b c i u e he, map_add,
    map_smul, smul_eq_mul, logChartBasis_coord_dx, add_comm, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- Such equations exist for the map of pairs: use the monomial theorem on the
images of the divisorial sections, not a separate monomiality assumption. -/
theorem exists_logPullEquations (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D) (hE : NC τ E)
    (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z) :
    ∃ (u : I → (Y.Os y)ˣ) (e : I → J → ℕ),
      ∀ i, p.mapOs y (x i) = ↑(u i) * ∏ j, z j ^ e i j := by
  let φ := (LogSch.divisorialMap p s).log.stalk y
  have h (i : I) : ∃ (u : (Y.Os y)ˣ) (e : J → ℕ),
      p.mapOs y (x i) = ↑u * ∏ j, z j ^ e j := by
    obtain ⟨e, he⟩ := (c.freeGenerators hE).monomial ((LogSch.divisorial Y Eᶜ).isLog y)
      (φ.map (logChartSection hD b i))
    obtain ⟨u, hu⟩ := he.symm
    refine ⟨u, e, ?_⟩
    rw [mul_comm, hu]
    exact (congrArg (p.mapOs y) (logChartSection_eq hD b i).symm).trans
      (φ.comm (logChartSection hD b i)).symm
  choose u e he using h
  exact ⟨u, e, he⟩

/-- Reduction along `zⱼ = 0` removes exactly the unit term. There is no such claim
for the unit coordinates of a full chart. -/
theorem logPullMatrix_residue (w : p ≫ π = τ) (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D)
    (hE : NC τ E) (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z) (i : I)
    (u : (Y.Os y)ˣ) (e : J → ℕ) (he : p.mapOs y (x i) = ↑u * ∏ j, z j ^ e j) (j : J)
    {R : Type*} [CommRing R] (σ : Y.Os y →+* R) (hj : σ (z j) = 0) :
    σ (logPullMatrix w s hD hE b c j i) = (e j : R) := by
  rw [logPullMatrix_entry w s hD hE b c i u e he, map_add, map_mul, map_mul, hj,
    zero_mul, mul_zero, add_zero, map_natCast]

open AffineSpace Scheme.IdealSheafData in
/-- At a nonunit coordinate the exponent is the exact order of the pulled-back
function. Pass to the actual SNC labels of a crossing chart and use their
monomial divisibility theorem. Unlike reading an integer from its residue,
this works in arbitrary characteristic. -/
theorem logPull_order (hE : NC τ E) (c : IsLogChart τ E y z) (a : X.Os (p y))
    (u : (Y.Os y)ˣ) (e : J → ℕ) (he : p.mapOs y a = ↑u * ∏ l, z l ^ e l)
    (j : J) (hj : ¬ IsUnit (z j)) (n : ℕ) : z j ^ n ∣ p.mapOs y a ↔ n ≤ e j := by
  classical
  rw [he, Units.dvd_mul_left]
  constructor
  · intro hd
    obtain ⟨U, hy, t, ht, et⟩ := c.exists_crossingChart hE.isClosed hE.isCartier
    let y' : U.toScheme := ⟨y, hy⟩
    let ρ : Y.Os y →+* U.toScheme.Os y' := U.ι.mapOs y'
    let L : J → U.toScheme.IdealSheafData := fun l ↦ (coordIdeal (Sp k) l).comap t
    have hs := ht.labels.restrict (Equiv.Set.univ J).symm.injective
    have hz (l : J) : (L l).stalk y' = Ideal.span {ρ (z l)} := by
      rw [show L l = (coordIdeal (Sp k) l).comap t from rfl, stalk_comap_coordIdeal]
      exact congrArg (fun v : U.toScheme.Os y' ↦ Ideal.span {v}) (et l)
    have hmem : y' ∈ (L j).support := by
      rw [mem_support_iff_stalk_ne_top, hz, Ne, Ideal.span_singleton_eq_top]
      exact fun hv ↦ hj ((isUnit_map_iff (U.ι.mapOs y') _).mp hv)
    let d : J → ℕ := fun l ↦ if l = j then n else 0
    have hsingle : (∏ l, z l ^ d l) = z j ^ n := by
      rw [Finset.prod_eq_single j]
      · simp [d]
      · intro l _ hl; simp [d, hl]
      · simp
    rw [← hsingle] at hd
    have hρ := map_dvd ρ hd
    simp only [map_prod, map_pow] at hρ
    have hle := ((hs.sncAt y').monomial_dvd (a := fun l ↦ ρ (z l)) hz d e).mp hρ j hmem
    simpa [d] using hle
  · intro hn
    exact (pow_dvd_pow _ hn).trans (Finset.dvd_prod_of_mem (fun l ↦ z l ^ e l) (Finset.mem_univ j))

/-- For arbitrary log forms, first pull back the scalars and then multiply by
this rectangular matrix. This is semilinearity over the actual stalk map. -/
theorem logPullMatrix_mulVec (w : p ≫ π = τ) (s : Set.MapsTo p Eᶜ Dᶜ) (hD : NC π D)
    (hE : NC τ E) (b : IsLogChart π D (p y) x) (c : IsLogChart τ E y z)
    (ω : logCotangent π D (p y)) :
    (logPullMatrix w s hD hE b c).mulVec (p.mapOs y ∘ (logChartBasis hD b).equivFun ω) =
      (logChartBasis hE c).equivFun ((mapOver w s).stalkOs y ω) := by
  funext j
  change (∑ i, logPullMatrix w s hD hE b c j i * p.mapOs y ((logChartBasis hD b).repr ω i)) =
    (logChartBasis hE c).coord j ((mapOver w s).stalkOs y ω)
  conv_rhs => rw [← (logChartBasis hD b).sum_repr ω, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, mul_comm]
  rfl
end Pullback

section Analytic
variable {Y Z : SchFT ℂ} {D : Set Y.X} {E : Set Z.X} {μ : Z ⟶ Y} {t : Z.ratPt}
  {I J : Type} [Fintype I] [Fintype J]
  {x : I → Y.X.Os (μ.hom t.val.support)} {z : J → Z.X.Os t.val.support}

/-- The algebraic-to-holomorphic stalk hom on the complex fibre. -/
abbrev logStalkToHol (t : Z.ratPt) : Z.X.Os t.val.support →+* HolOs t :=
  (Z.π.anHolMap (Sp.pt (.id ℂ))).stalk t

theorem logStalkToHol_pull (μ : Z ⟶ Y) (t : Z.ratPt) (a : Y.X.Os (μ.hom t.val.support)) :
    localPull μ t (logStalkToHol (μ.pt t) a) = logStalkToHol t (μ.hom.mapOs t.val.support a) := by
  obtain ⟨v, _, rfl⟩ := Y.X.exists_regAt a
  exact congrFun (μ.hom.anHolMap_naturality (𝟙 _) (μ.over.trans (Category.comp_id _).symm)
    (Scheme.pt.pt_id (Sp.pt (.id ℂ))) v) t

/-- This coframe identifies Deng's free factor with the scalar extension of the
algebraic logarithmic cotangent stalk, not a sheaf of all analytic log forms. -/
def logHolCoframe (t : Z.ratPt) (hE : NC Z.π E) {z : J → Z.X.Os t.val.support}
    (c : IsLogChart Z.π E t.val.support z) :
    letI := (logStalkToHol t).toAlgebra
    (J → HolOs t) ≃ₗ[HolOs t] HolOs t ⊗[Z.X.Os t.val.support] logCotangent Z.π E t.val.support :=
  letI := (logStalkToHol t).toAlgebra
  ((logChartBasis hE c).baseChange (HolOs t)).equivFun.symm

/-- Matrix over the same analytic local ring as `weightHiggsTensor`. -/
def logPullHolMatrix (μ : Z ⟶ Y) (t : Z.ratPt) (s : Set.MapsTo μ.hom Eᶜ Dᶜ)
    (hD : NC Y.π D) (hE : NC Z.π E) {x : I → Y.X.Os (μ.hom t.val.support)}
    {z : J → Z.X.Os t.val.support} (b : IsLogChart Y.π D (μ.hom t.val.support) x)
    (c : IsLogChart Z.π E t.val.support z) : Matrix J I (HolOs t) :=
  (logPullMatrix μ.over s hD hE b c).map (logStalkToHol t)

/-- After pulling back the coefficients via `localPull`, the holomorphic matrix
acts on algebraic covectors by the actual logarithmic differential. -/
theorem logPullHolMatrix_pull (s : Set.MapsTo μ.hom Eᶜ Dᶜ) (hD : NC Y.π D) (hE : NC Z.π E)
    (b : IsLogChart Y.π D (μ.hom t.val.support) x) (c : IsLogChart Z.π E t.val.support z)
    (ω : logCotangent Y.π D (μ.hom t.val.support)) :
    letI := (logStalkToHol t).toAlgebra
    logHolCoframe t hE c ((logPullHolMatrix μ t s hD hE b c).mulVec
        (fun i ↦ localPull μ t (logStalkToHol (μ.pt t) ((logChartBasis hD b).coord i ω)))) =
      (1 : HolOs t) ⊗ₜ[Z.X.Os t.val.support] (mapOver μ.over s).stalkOs t.val.support ω := by
  let _ := (logStalkToHol t).toAlgebra
  apply (logHolCoframe t hE c).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext j
  have eq := congrArg (logStalkToHol t) (congrFun (logPullMatrix_mulVec μ.over s hD hE b c ω) j)
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul] at eq
  simp only [logPullHolMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, logStalkToHol_pull,
    logHolCoframe, LinearEquiv.symm_symm, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  exact eq

/-- The `i`th column is the scalar extension of the pulled-back basis covector. -/
theorem logPullHolMatrix_column (s : Set.MapsTo μ.hom Eᶜ Dᶜ) (hD : NC Y.π D) (hE : NC Z.π E)
    (b : IsLogChart Y.π D (μ.hom t.val.support) x) (c : IsLogChart Z.π E t.val.support z) (i : I) :
    letI := (logStalkToHol t).toAlgebra
    logHolCoframe t hE c (fun j ↦ logPullHolMatrix μ t s hD hE b c j i) =
      (1 : HolOs t) ⊗ₜ[Z.X.Os t.val.support]
        (mapOver μ.over s).stalkOs t.val.support (logChartBasis hD b i) := by
  classical
  let _ := (logStalkToHol t).toAlgebra
  rw [← logPullHolMatrix_pull s hD hE b c]
  congr 1
  funext j
  simp [Module.Basis.coord_apply, Finsupp.single_apply, Matrix.mulVec, dotProduct, apply_ite]

variable {U : Set Y.ratPt} {T : Set Z.ratPt} {ι κ : Type*} [DecidableEq ι] [Fintype ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {F : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- On the reduced inverse image, combine the pulled-back Higgs coefficients using
the actual log Jacobian. In the scalar-extended log stalk the result on a pulled
section is the sum of the pulled actions tensored with the pulled covectors.
No growth estimate upstairs or equality of coordinate matrices is assumed. -/
theorem weightHiggsTensor_logPull [DecidableEq J] (hD : NC Y.π D)
    (hE : NC Z.π (μ.hom ⁻¹' D)) (b : IsLogChart Y.π D (μ.hom t.val.support) x)
    (c : IsLogChart Z.π (μ.hom ⁻¹' D) t.val.support z) (h : Set.MapsTo μ.pt T U)
    (hF : ∀ i, HiggsNear m n (μ.pt t) (F i)) (g : weightStalk m (μ.pt t)) :
    letI := (logStalkToHol t).toAlgebra
    let s : Set.MapsTo μ.hom (μ.hom ⁻¹' D)ᶜ Dᶜ := fun _ ha ↦ ha
    let M := logPullHolMatrix μ t s hD hE b c
    let hP := fun i ↦ (hF i).pullback hD.isClosed hD.isCartier h
    let N := weightStalk (V := fun p ↦ W (restrictMapOn μ D h p)) (pullMetric h n) t
    (logHolCoframe t hE c).toLinearMap.lTensor N
        (weightHiggsTensor hE.isClosed (fun j ↦ HiggsNear.combination hP (M j))
          (weightPull m t hD.isClosed hD.isCartier h g)) =
      ∑ i, weightPull n t hD.isClosed hD.isCartier h (weightHiggs hD.isClosed (hF i) g) ⊗ₜ[HolOs t]
        ((1 : HolOs t) ⊗ₜ[Z.X.Os t.val.support]
          (mapOver μ.over s).stalkOs t.val.support (logChartBasis hD b i)) := by
  let _ := (logStalkToHol t).toAlgebra
  intro s M hP N
  have exp : weightHiggsTensor hE.isClosed (fun j ↦ HiggsNear.combination hP (M j))
      (weightPull m t hD.isClosed hD.isCartier h g) =
      ∑ i, weightPull n t hD.isClosed hD.isCartier h (weightHiggs hD.isClosed (hF i) g) ⊗ₜ[HolOs t]
        (fun j ↦ M j i) := by
    apply (TensorProduct.piScalarRight (HolOs t) (HolOs t) N J).injective
    funext j
    rw [weightHiggsTensor_component hE.isClosed (fun j ↦ HiggsNear.combination hP (M j)),
      weightHiggs_combination hE.isClosed hP (M j)]
    simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : N ↦ M j i • v) (weightHiggs_pull (hF i) hD.isClosed hD.isCartier h g)
  rw [exp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  exact congrArg (fun v ↦ _ ⊗ₜ[HolOs t] v) (logPullHolMatrix_column s hD hE b c i)
end Analytic

#print axioms logPullMatrix_entry
#print axioms exists_logPullEquations
#print axioms logPullMatrix_residue
#print axioms logPull_order
#print axioms logPullMatrix_mulVec
#print axioms logPullHolMatrix_pull
#print axioms weightHiggsTensor_logPull
end Positive.Active.Deng
end
