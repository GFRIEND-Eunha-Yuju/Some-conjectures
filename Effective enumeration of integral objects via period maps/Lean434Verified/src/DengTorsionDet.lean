import DengImageSheaf
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-! # The determinant of a finite type sheaf of generic rank `r`

`ModSh.detLine` only specifies the answer for a vector bundle of constant rank.
Instead, take the top exterior power, divide by the kernel of generization, and
use its sheaf double dual. We work locally, without any positivity assertion.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open KernelSym
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace TorsionDet
section Algebra
variable {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]

/-- Divide a linear functional by a nonzero common divisor of all its values. -/
private theorem divide_form (a : Dual R V) {c : R} (hc : c ≠ 0)
    (h : ∀ v, c ∣ a v) : ∃ b : Dual R V, ∀ v, a v = c * b v := by
  choose b hb using h
  refine ⟨{ toFun := b, map_add' := ?_, map_smul' := ?_ }, hb⟩
  · intro u v
    apply mul_left_cancel₀ hc
    rw [mul_add, ← hb, ← hb, ← hb, map_add]
  · intro t v
    change b (t • v) = t * b v
    apply mul_left_cancel₀ hc
    rw [mul_left_comm, ← hb, ← hb, map_smul, smul_eq_mul]

/-- A nonzero ideal in a UFD has a primitive embedding. Choose a functional whose
value on a fixed element is minimal for strict divisibility, not ideal inclusion. -/
private theorem primitive_form [UniqueFactorizationMonoid R] {w : V}
    {j : Dual R V} (hw : j w ≠ 0) :
    ∃ a : Dual R V, a w ≠ 0 ∧ ∀ c : R, (∀ v, c ∣ a v) → IsUnit c := by
  let S := {t : R | t ≠ 0 ∧ ∃ b : Dual R V, b w = t}
  obtain ⟨_, ⟨ha, a, rfl⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min S
    ⟨j w, hw, j, rfl⟩
  refine ⟨a, ha, fun c hc ↦ ?_⟩
  obtain ⟨b, hb⟩ := divide_form a (ne_zero_of_dvd_ne_zero ha (hc w)) hc
  have hn : b w ≠ 0 := right_ne_zero_of_mul (by rwa [← hb])
  by_contra hu
  exact hmin (b w) ⟨hn, b, rfl⟩ ⟨hn, c, hu, (hb w).trans (mul_comm _ _)⟩

/-- A primitive embedding generates the full dual. The reduced denominator
of a ratio of functionals divides every value of the primitive one. -/
private theorem dual_generator [UniqueFactorizationMonoid R]
    (j : Dual R V) (hj : Injective j) (w : V) (hw : j w ≠ 0) :
    ∃ a : Dual R V, Bijective (LinearMap.toSpanSingleton R (Dual R V) a) ∧
      ∀ c : R, (∀ v, c ∣ a v) → IsUnit c := by
  obtain ⟨a, ha, hprim⟩ := primitive_form hw
  have he (v : V) : a w • v = a v • w := by
    apply hj
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (a v)]
    have e : j v • w = j w • v := hj (by rw [map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm])
    simpa only [map_smul, smul_eq_mul] using congrArg a e
  refine ⟨a, ⟨?_, ?_⟩, hprim⟩
  · intro r s h
    exact mul_right_cancel₀ ha (DFunLike.congr_fun h w)
  · intro b
    obtain ⟨p, q, t, hpq, hp, hq⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors (a w) ha (b w)
    have ht : t ≠ 0 := left_ne_zero_of_mul (by rwa [hp])
    have eq (v : V) : p * b v = q * a v := by
      apply mul_left_cancel₀ ht
      rw [← mul_assoc, ← mul_assoc, hp, hq, mul_comm (b w)]
      simpa only [map_smul, smul_eq_mul] using congrArg b (he v)
    have hu := hprim p fun v ↦ hpq.dvd_of_dvd_mul_left ⟨b v, (eq v).symm⟩
    obtain ⟨r, hr⟩ := (hu.dvd : p ∣ q)
    refine ⟨r, LinearMap.ext fun v ↦ ?_⟩
    change r * a v = b v
    apply mul_left_cancel₀ hu.ne_zero
    rw [← mul_assoc, ← hr, eq]

end Algebra

variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- Inverse image of a generic subspace under generization. On a regular section,
membership is constant throughout the open on which the section is defined. -/
def fromGeneric (M : ModSh.{0,0,0} X.𝒪) (P : Submodule (X.𝒪 η) (M η)) : M.Sub where
  stalk x := P.comap ((genericGen x).actMod M)
  isOpen := by
    intro U s hs p u hu
    refine ⟨U, u, 𝟙 _, rfl, fun q z ↦ ?_⟩
    change (genericGen p).act M.sheets (s p u) ∈ P at hu
    change (genericGen q).act M.sheets (s q z) ∈ P
    rw [(genericGen p).act_good hs u] at hu
    rw [(genericGen q).act_good hs z]
    exact hu

/-- Here torsion always means the kernel of generization to the generic stalk. -/
abbrev torsion (M : ModSh.{0,0,0} X.𝒪) := fromGeneric M ⊥

lemma quotient_zero_iff (x : X) (v : M x) :
    (torsion M).mkQ x v = 0 ↔ (genericGen x).actMod M v = 0 :=
  Submodule.Quotient.mk_eq_zero ((torsion M).stalk x)

lemma quotient_generic_bijective (M : ModSh.{0,0,0} X.𝒪) :
    Bijective ((torsion M).mkQ η) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (torsion M).mkQ_surjective η⟩
  intro v hv
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  rwa [quotient_zero_iff, (genericGen η).actMod_regAt hs] at hv

/-- Generization commutes also with a morphism specified only as a germ. -/
private lemma generic_comm {N : ModSh.{0,0,0} X.𝒪} {x : X}
    {f : ∀ y, M y →ₗ[X.𝒪 y] N y} (hf : M.HomRegAt N x f) (v : M x) :
    (genericGen x).actMod N (f x v) = f η ((genericGen x).actMod M v) := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  rw [(genericGen x).actMod_regAt hs]
  exact (genericGen x).actMod_regAt (hf.regAt hs)

/-- Clear one common denominator in a generic row, then extend the integral
coefficients to germs. No extension of a rational frame is assumed. -/
private lemma clear_row (x : X) {ι : Type} [Finite ι]
    (f : (X.𝒪.free ι) η →ₗ[X.𝒪 η] X.𝒪 η) :
    ∃ g : ∀ y, (X.𝒪.free ι) y →ₗ[X.𝒪 y] X.𝒪 y,
      (X.𝒪.free ι).HomRegAt X.𝒪.self x g ∧ ∃ c : X.𝒪 η, c ≠ 0 ∧ g η = c • f := by
  classical
  let := (X.generizationOs (X.genericSpecializes x)).toAlgebra
  let := X.genericFraction x
  let a : ι → X.Os η := fun i ↦ f (Finsupp.single i 1)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (X.Os x)) a
  let c := X.generizationOs (X.genericSpecializes x) b.val
  have hc : c ≠ 0 := (map_ne_zero_iff _ (X.generizationOs_injective _)).mpr
    (nonZeroDivisors.ne_zero b.property)
  have h (i : ι) : ∃ s : X.Raw, X.RegAt x s ∧ s η = c * a i := by
    obtain ⟨v, hv⟩ := hb i
    obtain ⟨s, hs, he⟩ := X.exists_regAt v
    refine ⟨s, hs, ?_⟩
    rw [← hs.generizationOs (X.genericSpecializes x), he]
    rw [Algebra.smul_def] at hv
    exact hv
  choose s hs he using h
  refine ⟨_, ModSh.homRegAt_linearCombination (M := X.𝒪.self)
    (s := fun y i ↦ s i y) (fun i ↦ (hs i).to𝒪), c, hc, QC.free_ext fun i ↦ ?_⟩
  rw [Finsupp.linearCombination_single, one_smul]
  exact he i

/-- The kernel of the cleared row cuts out exactly the generic kernel of
our local generators; this works even if their target was only finite type. -/
private lemma row_kernel {x : X} {ι : Type} {p : ∀ y, (X.𝒪.free ι) y →ₗ[X.𝒪 y] M y}
    {g : ∀ y, (X.𝒪.free ι) y →ₗ[X.𝒪 y] X.𝒪 y} (e : M η ≃ₗ[X.𝒪 η] X.𝒪 η)
    {c : X.𝒪 η} (hc : c ≠ 0) (he : g η = c • (e.toLinearMap.comp (p η)))
    (hg : (X.𝒪.free ι).HomRegAt X.𝒪.self x g) (v : (X.𝒪.free ι) x) :
    g x v = 0 ↔ p η ((genericGen x).actMod (X.𝒪.free ι) v) = 0 := by
  let : IsDomain (X.𝒪 η) := inferInstanceAs (IsDomain (X.Os η))
  rw [← (map_eq_zero_iff ((genericGen x).actMod X.𝒪.self)
    (X.𝒪.vb_self x).generic_injective), generic_comm hg, he]
  change c * e _ = 0 ↔ _
  rw [mul_eq_zero, or_iff_right hc, map_eq_zero_iff e e.injective]

private lemma local_facts (hM : M.FT) (e : M η ≃ₗ[X.𝒪 η] X.𝒪 η) (x : X) :
    (torsion M).quotient.QCAt x ∧
      ∃ j : Dual (X.𝒪 x) ((torsion M).quotient x), Injective j ∧ ∃ w, j w ≠ 0 := by
  obtain ⟨ι, hι, hgen⟩ := hM x
  obtain ⟨p, hp, hs⟩ := ModSh.genAt_iff.mp hgen
  obtain ⟨g, hg, c, hc, he⟩ := clear_row x (e.toLinearMap.comp (p η))
  let S := fromGeneric (X.𝒪.free ι) (LinearMap.ker (p η))
  let q := (torsion M).mkQ
  let f := fun y ↦ (q y).comp (p y)
  have hf : (X.𝒪.free ι).HomRegAt (torsion M).quotient x f := (q.homRegAt x).comp hp
  have hfs : ∀ᶠ y in 𝓝 x, Surjective (f y) :=
    hs.mono fun y hy ↦ ((torsion M).mkQ_surjective y).comp hy
  have hker : ∀ᶠ y in 𝓝 x, ∀ v, f y v = 0 ↔ g y v = 0 := by
    filter_upwards [hp.eventually, hg.eventually] with y hpy hgy v
    change (torsion M).mkQ y (p y v) = 0 ↔ _
    rw [quotient_zero_iff, generic_comm hpy, row_kernel e hc he hgy]
  constructor
  · have hs' : ∀ᶠ y in 𝓝 x, Exact (S.subtype y) (g y) := by
      filter_upwards [hg.eventually] with y hgy v
      rw [row_kernel e hc he hgy]
      exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩
    have ht : ∀ᶠ y in 𝓝 x, Exact (S.subtype y) (f y) := by
      filter_upwards [hs', hker] with y hy hky v using (hky v).trans (hy v)
    have hfree := (X.𝒪.vb_free ι).qc x
    have hS : S.mod.QCAt x := .of_left_exact (S.subtype.homRegAt x) hg
      (Eventually.of_forall S.subtype_injective) hs' hfree (X.𝒪.vb_self.qc x)
    exact .of_right_exact (S.subtype.homRegAt x) hf ht hfs hS hfree
  · have hn : g x ≠ 0 := by
      intro hz
      have hz' : g η = 0 := (genericGen x).mem_of_nhds
        ((X.𝒪.vb_free ι).ft x |>.eventually_zero hg hz)
      have hpη : Surjective (p η) := (genericGen x).mem_of_nhds hs
      obtain ⟨v, hv⟩ := hpη (e.symm 1)
      apply hc
      have ht : c * e (p η v) = 0 := DFunLike.congr_fun (he.symm.trans hz') v
      rwa [hv, e.apply_symm_apply, mul_one] at ht
    have hsx := hfs.self_of_nhds
    have hk := hker.self_of_nhds
    obtain ⟨j, hj⟩ := QC.exists_desc_of_ker_le (f := g x) hsx (fun v hv ↦ (hk v).mp hv)
    refine ⟨j, (injective_iff_map_eq_zero j).mpr ?_, ?_⟩
    · intro w hw
      obtain ⟨v, rfl⟩ := hsx w
      exact (hk v).mpr ((DFunLike.congr_fun hj v).symm.trans hw)
    · by_contra! hz
      exact hn (LinearMap.ext fun v ↦ (DFunLike.congr_fun hj v).symm.trans (hz _))

/-- The generic rank-one quotient is coherent, without assuming QC of the input. -/
theorem quotient_fp [IsLocallyNoetherian X] (hM : M.FT)
    (e : M η ≃ₗ[X.𝒪 η] X.𝒪 η) : (torsion M).quotient.FP := by
  intro x
  exact ModSh.fpAt_iff_qc_ft.mpr ⟨(local_facts hM e x).1,
    (hM x).of_surjective ((torsion M).mkQ.homRegAt x)
      (Eventually.of_forall (torsion M).mkQ_surjective)⟩

omit [IsIntegral X] in
/-- Finite generation descends through the exterior power of a local cover. -/
theorem exterior_ft (hM : M.FT) (r : ℕ) : (M.exterior r).FT := by
  intro x
  obtain ⟨ι, hι, hgen⟩ := hM x
  obtain ⟨g, hg, hs⟩ := ModSh.genAt_iff.mp hgen
  exact (((X.𝒪.vb_free ι).exterior r).ft x).of_surjective (hg.exterior r)
    (hs.mono fun _ hy ↦ Wedge.map_surjective hy)

variable {E : ModSh.{0,0,0} X.𝒪} {r : ℕ}

/-- Only the generic fiber needs a basis; this includes rank zero. -/
def genericVolume (hE : E.FT) (hr : finrank (X.𝒪 η) (E η) = r) :
    (E.exterior r) η ≃ₗ[X.𝒪 η] X.𝒪 η := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE η).finite
  exact Wedge.volume (finBasisOfFinrankEq (X.𝒪 η) (E η) hr)

/-- The torsion-free part of the top wedge. -/
abbrev wedgeImage (E : ModSh.{0,0,0} X.𝒪) (r : ℕ) := (torsion (E.exterior r)).quotient

/-- Generic rank, with no assertion of constant rank on the closed fibers. -/
abbrev genericRank (E : ModSh.{0,0,0} X.𝒪) := finrank (X.𝒪 η) (E η)

variable (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hr : genericRank E = r)

include π hE hr in
theorem wedgeImage_fp : (wedgeImage E r).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact quotient_fp (exterior_ft hE r) (genericVolume hE hr)

include π in
theorem wedgeDual_fp : ((wedgeImage_fp π hE hr).ihom X.𝒪.self).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact dual_fp (wedgeImage_fp π hE hr)

include π hE hr in
/-- A stalk generator of the dual with no common divisor. Smoothness supplies
factoriality of each local ring; no factoriality of an affine chart is needed. -/
private theorem stalk_generator (x : X) :
    ∃ a : Dual (X.𝒪 x) (wedgeImage E r x),
      Bijective (LinearMap.toSpanSingleton (X.𝒪 x) _ a) ∧
      ∀ c : X.𝒪 x, (∀ v, c ∣ a v) → IsUnit c := by
  obtain ⟨j, hj, w, hw⟩ := (local_facts (exterior_ft hE r) (genericVolume hE hr) x).2
  let := (π.smoothAt x).isRegularLocalRing
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  let : UniqueFactorizationMonoid (X.𝒪 x) :=
    IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  exact dual_generator j hj w hw

/-- The actual sheaf double dual `(∧ʳ E / ker(gen))**`. -/
abbrev detSheaf := hull (wedgeImage_fp π hE hr) (wedgeDual_fp π hE hr)

theorem detSheaf_free (x : X) : (detSheaf π hE hr).FreeAt x Unit := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨a, h, -⟩ := stalk_generator π hE hr x
  let b := (Basis.singleton Unit (X.𝒪 x)).map (LinearEquiv.ofBijective _ h)
  exact (dual_fp (wedgeDual_fp π hE hr) x).freeAt b.dualBasis

private theorem exists_detLine : ∃ L : X.Line, Nonempty (L.toMod.Equiv (detSheaf π hE hr)) :=
  ModSh.exists_lineBundle_iff.mpr (detSheaf_free π hE hr)

/-- An actual line bundle representing the determinant, not an arbitrary target twist. -/
def detLine : X.Line := (exists_detLine π hE hr).choose

def detEquiv : (detLine π hE hr).toMod.Equiv (detSheaf π hE hr) :=
  Classical.choice (exists_detLine π hE hr).choose_spec

/-- Quotient, canonical evaluation, and identification with the representing line. -/
def detMap : (E.exterior r).Hom (detLine π hE hr).toMod :=
  (detEquiv π hE hr).symm.toHom.comp
    ((intoHull (wedgeImage_fp π hE hr) (wedgeDual_fp π hE hr)).comp (torsion _).mkQ)

lemma detMap_eval (x : X) (v : (E.exterior r) x) (a : Dual (X.𝒪 x) (wedgeImage E r x)) :
    detEquiv π hE hr x (detMap π hE hr x v) a = a ((torsion (E.exterior r)).mkQ x v) := by
  let e := detEquiv π hE hr x
  change e (e.symm (Dual.eval (X.𝒪 x) (wedgeImage E r x) _)) a = _
  rw [e.apply_symm_apply]
  rfl

/-- The exterior map kills precisely those germs vanishing at the generic point. -/
theorem detMap_zero_iff (x : X) (v : (E.exterior r) x) :
    detMap π hE hr x v = 0 ↔ (genericGen x).actMod (E.exterior r) v = 0 := by
  rw [← quotient_zero_iff]
  constructor
  · intro hv
    obtain ⟨j, hj, -⟩ := (local_facts (exterior_ft hE r) (genericVolume hE hr) x).2
    apply hj
    rw [map_zero, ← detMap_eval π hE hr, hv, map_zero]
    rfl
  · intro hv
    change (detEquiv π hE hr x).symm
      (Dual.eval (X.𝒪 x) (wedgeImage E r x) ((torsion (E.exterior r)).mkQ x v)) = 0
    rw [hv, map_zero, map_zero]

/-- In every local trivialization the determinant values have no common
nonunit factor. In particular the construction has no extra divisorial twist. -/
theorem detMap_primitive (x : X) (c : X.𝒪 x)
    (hc : ∀ v, c ∣ (detMap π hE hr x v : X.𝒪 x)) : IsUnit c := by
  obtain ⟨a, -, ha⟩ := stalk_generator π hE hr x
  apply ha c
  intro w
  obtain ⟨v, rfl⟩ := (torsion (E.exterior r)).mkQ_surjective x w
  obtain ⟨t, ht⟩ := hc v
  change detMap π hE hr x v = c • (show (detLine π hE hr).toMod x from t) at ht
  rw [← detMap_eval π hE hr, ht, map_smul]
  exact ⟨_, rfl⟩

/-- At a PID stalk (in particular a DVR) the exterior map is surjective. -/
theorem detMap_surjective_of_pid (x : X) [IsPrincipalIdealRing (X.Os x)] :
    Surjective (detMap π hE hr x) := by
  let : IsPrincipalIdealRing (X.𝒪 x) := inferInstanceAs (IsPrincipalIdealRing (X.Os x))
  let I : Ideal (X.𝒪 x) := LinearMap.range
    (show (E.exterior r) x →ₗ[X.𝒪 x] X.𝒪 x from detMap π hE hr x)
  have hu := detMap_primitive π hE hr x (Submodule.IsPrincipal.generator I)
    fun v ↦ (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp ⟨v, rfl⟩
  intro t
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr hu.dvd

theorem detMap_generic_bijective : Bijective (detMap π hE hr η) := by
  let : Field (X.Os η) := X.fieldGeneric
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, detMap_surjective_of_pid π hE hr η⟩
  intro v hv
  apply (quotient_generic_bijective _).injective
  rw [map_zero, quotient_zero_iff]
  exact (detMap_zero_iff π hE hr η v).mp hv

theorem detMap_generic_ne : detMap π hE hr η ≠ 0 := by
  obtain ⟨v, hv⟩ := (detMap_generic_bijective π hE hr).surjective
    (show (detLine π hE hr).toMod η from (1 : X.Os η))
  intro h
  rw [h] at hv
  exact zero_ne_one (show (0 : X.Os η) = 1 from hv)

theorem detMap_ne : detMap π hE hr ≠ 0 := by
  intro h
  apply detMap_generic_ne π hE hr
  rw [h]
  rfl

end TorsionDet

open TorsionDet
variable {X : Scheme.{0}} [IsIntegral X] {E M K : ModSh.{0,0,0} X.𝒪} {r : ℕ} {H : X.Line}
local notation "η" => genericPoint X

/-- Smooth integral complex schemes suffice; no projectivity, quasi-coherence
or local freeness of `E` is required. The witness is `TorsionDet.detLine`. -/
theorem exists_torsion_det (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT)
    (hr : finrank (X.𝒪 η) (E η) = r) :
    ∃ L : X.Line, ∃ f : (E.exterior r).Hom L.toMod, f η ≠ 0 :=
  ⟨detLine π hE hr, detMap π hE hr, detMap_generic_ne π hE hr⟩

open Higgs SymBoundary OAI.NumberTheory.Vojta.Geometry.Volume

/-- The actual contraction image is generated by the contraction source,
then twisted back. No finiteness property of the ambient kernel is needed. -/
theorem sliceSheaf_ft (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) : (sliceSheaf hM u).FT := by
  let f := contractCoeff hM u
  have h := (dual_vbOfRank (rank_of_vb hM)).vb.ft
  apply ModSh.FT.twist
  refine h.of_surjective (f.codRestrict f.range (fun _ v ↦ ⟨v, rfl⟩)) ?_
  rintro x ⟨_, v, rfl⟩
  exact ⟨v, rfl⟩

variable (π : X ⟶ Sp ℂ) [Smooth π] (hM : M.VB) (u : H.toMod.Hom (K.tensor M))

/-- Determinant of the untwisted image in the kernel, not of its ambient bundle. -/
abbrev sliceDetLine : X.Line :=
  detLine π (sliceSheaf_ft hM u) (r := sliceRank hM u) rfl

abbrev sliceDetMap : ((sliceSheaf hM u).exterior (sliceRank hM u)).Hom
    (sliceDetLine π hM u).toMod :=
  detMap π (sliceSheaf_ft hM u) (r := sliceRank hM u) rfl

theorem sliceDetMap_generic_ne : sliceDetMap π hM u η ≠ 0 :=
  detMap_generic_ne π (sliceSheaf_ft hM u) (r := sliceRank hM u) rfl

/-- The nonzero map input of `big_of_slice_det_map`; the bigness input is separate. -/
theorem sliceDetMap_ne : sliceDetMap π hM u ≠ 0 :=
  detMap_ne π (sliceSheaf_ft hM u) (r := sliceRank hM u) rfl

#print axioms TorsionDet.detSheaf_free
#print axioms TorsionDet.detMap_zero_iff
#print axioms TorsionDet.detMap_primitive
#print axioms TorsionDet.detMap_surjective_of_pid
#print axioms TorsionDet.detMap_generic_bijective
#print axioms exists_torsion_det
#print axioms sliceDetMap_generic_ne
#print axioms sliceDetMap_ne
end Positive.Active.Deng
end
