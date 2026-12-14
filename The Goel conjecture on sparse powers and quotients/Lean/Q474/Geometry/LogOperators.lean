import Q474.Geometry.Graph
import Q474.Geometry.PluckerSections
import Q474.Geometry.TranscendentalDerivation
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Logarithmic tangent vectors at a stalk of an integral scheme act on its
function field. Each principal ideal from the boundary monoid is stable.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

namespace Q474.Geometry

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} {D : Set X} {n : ℕ}

set_option maxHeartbeats 1200000 in
/-- Apply a local linear functional to the logarithmic differential,
then extend the resulting derivation to the generic point. -/
theorem exists_log_derivation (π : X ⟶ Sp K) (D : Set X) (x : X)
    (l : logCotangent π D x →ₗ[X.Os x] X.Os x) :
    letI := π.spFn.toAlgebra
    ∃ T : Derivation K X.Fn X.Fn, ∀ a : X.Os x,
      T (X.toFn x a) = X.toFn x (l (logCotangent.dx π D x a)) := by
  let _ := π.spFn.toAlgebra
  let _ := (π.spOs x).toAlgebra
  let _ : IsScalarTower K (X.Os x) X.Fn :=
    .of_algebraMap_eq fun a => (π.toFn_spOs x a).symm
  let _ : Algebra.FormallyEtale (X.Os x) X.Fn :=
    Algebra.FormallyEtale.of_isLocalization (X.Os x)⁰
  have constants (a : K) : logCotangent.dx π D x (π.spOs x a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [← logCotangent.inclusion_dx, π.spOs_apply, e, π.rawMap_apply,
      cotangent.dx_rel]
    exact map_zero ((logCotangent.inclusion π D).stalkOs x)
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄K] →ₗ[X.Os x] logCotangent π D x,
      ∀ a, u (KaehlerDifferential.D K (X.Os x) a) = logCotangent.dx π D x a :=
    Diff.exists_ofKaehler (A := K) (B := X.Os x)
      (E := (logCotangent.family π D).diff.stalk x) constants
  let d := ((Algebra.linearMap (X.Os x) X.Fn).comp (l.comp u)).compDer
    (KaehlerDifferential.D K (X.Os x))
  obtain ⟨T, hT⟩ := exists_extension_derivation_formallyEtale d
  refine ⟨T, fun a => (hT a).trans ?_⟩
  change X.toFn x (l (u (KaehlerDifferential.D K (X.Os x) a))) = _
  rw [hu]

open logCotangent hiding dlog

/-- Every interior unit supplies a numerator and a denominator in the
actual divisorial monoid of the boundary stalk. -/
theorem exists_boundary_ratios [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type} (h : SNCN π D n) (x : X) (f : ι → X.Raw)
    (hf : ∀ i, X.RegOn Dᶜ (f i)) (hu : ∀ i y, y ∉ D → IsUnit (f i y)) :
    ∃ a b : ι → MonoidAt D x,
      (∀ j, X.toFn x (α D x (b j)) ≠ 0) ∧
      (∀ j, X.atGen (f j) ≠ 0) ∧
      ∀ j, X.atGen (f j) = X.toFn x (α D x (a j)) / X.toFn x (α D x (b j)) := by
  have hc := h.snc.nc.isClosed
  have hd := h.snc.nc.isCartier
  have hg := generic_off hc hd
  choose p q hp hq hpu hqu he using fun j => boundary_fraction hc hd (hf j) (hu j) x
  let a : ι → MonoidAt D x := fun j =>
    ⟨p j x, (LogSch.mem_divisorialSub X Dᶜ (hp j)).mpr (.of_forall (hpu j))⟩
  let b : ι → MonoidAt D x := fun j =>
    ⟨q j x, (LogSch.mem_divisorialSub X Dᶜ (hq j)).mpr (.of_forall (hqu j))⟩
  refine ⟨a, b, ?_, fun j => (show IsUnit (X.atGen (f j)) from hu j _ hg).ne_zero, ?_⟩
  · intro j
    change X.toFn x (q j x) ≠ 0
    rw [(hq j).toFn]
    exact (show IsUnit (X.atGen (q j)) from hqu j _ hg).ne_zero
  · intro j
    change X.atGen (f j) = X.toFn x (p j x) / X.toFn x (q j x)
    rw [(hp j).toFn, (hq j).toFn, he j]

set_option maxHeartbeats 1000000 in
/-- The logarithmic tangent vector preserves every local boundary
equation and every multiple of that equation. -/
theorem exists_boundary_derivation (π : X ⟶ Sp K) (D : Set X) (x : X)
    (l : logCotangent π D x →ₗ[X.Os x] X.Os x) :
    letI := π.spFn.toAlgebra
    ∃ T : Derivation K X.Fn X.Fn,
      (∀ m : MonoidAt D x,
        T (X.toFn x (α D x m)) = X.toFn x (α D x m) * X.toFn x (l (logCotangent.dlog π D x m))) ∧
      ∀ (m : MonoidAt D x) (a : X.Os x), α D x m ∣ a →
        ∃ b : X.Os x, α D x m ∣ b ∧ T (X.toFn x a) = X.toFn x b := by
  let _ := π.spFn.toAlgebra
  obtain ⟨T, hT⟩ := exists_log_derivation π D x l
  have hm (m : MonoidAt D x) :
      T (X.toFn x (α D x m)) = X.toFn x (α D x m) * X.toFn x (l (logCotangent.dlog π D x m)) := by
    rw [hT, dx_α, map_smul, smul_eq_mul, map_mul]
  refine ⟨T, hm, ?_⟩
  rintro m _ ⟨c, rfl⟩
  refine ⟨α D x m * (l (dx π D x c) + c * l (logCotangent.dlog π D x m)), dvd_mul_right _ _, ?_⟩
  rw [map_mul, T.leibniz, hm, hT, smul_eq_mul, smul_eq_mul, map_mul, map_add, map_mul]
  ring

private theorem derivative_ratio {k F : Type*} [Field k] [Field F] [Algebra k F]
    (T : Derivation k F F) (a b u v : F) (hb : b ≠ 0)
    (ha' : T a = a * u) (hb' : T b = b * v) :
    T (a / b) = a / b * (u - v) := by
  rw [T.leibniz_div, ha', hb']
  simp only [smul_eq_mul]
  field_simp

set_option maxHeartbeats 1500000 in
/-- The dual basis to a unimodular tuple of logarithmic differentials
acts as the Euler operators on the corresponding ratios of characters. -/
theorem exists_boundary_euler (h : SNCN π D n) (x : X)
    (a b : Fin n → MonoidAt D x) (hb : ∀ j, X.toFn x (α D x (b j)) ≠ 0)
    (det : IsUnit (h.logCot.volume x (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j)))) :
    letI := π.spFn.toAlgebra
    ∃ T : Fin n → Derivation K X.Fn X.Fn,
      (∀ i j, T i (X.toFn x (α D x (a j)) / X.toFn x (α D x (b j))) =
        if i = j then X.toFn x (α D x (a j)) / X.toFn x (α D x (b j)) else 0) ∧
      ∀ i (m : MonoidAt D x) (z : X.Os x), α D x m ∣ z →
        ∃ w : X.Os x, α D x m ∣ w ∧ T i (X.toFn x z) = X.toFn x w := by
  let _ := π.spFn.toAlgebra
  obtain ⟨basis, he⟩ := (h.logCot.isUnit_volume_iff _).mp det
  choose T hT stable using fun i => exists_boundary_derivation π D x (basis.coord i)
  refine ⟨T, ?_, stable⟩
  intro i j
  rw [derivative_ratio (T i) _ _ _ _ (hb j) (hT i (a j)) (hT i (b j)),
    ← map_sub, ← map_sub]
  have he' : basis j = logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j) := congrFun he j
  rw [← he']
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

open LineBundle Filter

omit [IsIntegral X] in
/-- At a point of the boundary with principal maximal ideal, its generator
belongs to the divisorial monoid. It divides a local boundary equation,
which is invertible off the boundary. -/
theorem exists_boundary_generator (h : SNCN π D n) (x : X) (hx : x ∈ D)
    [(IsLocalRing.maximalIdeal (X.Os x)).IsPrincipal] :
    ∃ m : MonoidAt D x, ∀ z : X.Os x,
      z ∈ IsLocalRing.maximalIdeal (X.Os x) ↔ α D x m ∣ z := by
  let I := IsLocalRing.maximalIdeal (X.Os x)
  let p := Submodule.IsPrincipal.generator I
  have hp (z : X.Os x) : z ∈ I ↔ p ∣ z :=
    Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hd := h.snc.nc.isCartier
  obtain ⟨v, hv⟩ := (boundaryLine D).exists_frame' x
  let a := (v⁻¹).val * boundarySection D
  have ha : X.RegAt x a := hv.frame_iff'.mp ((cuts_boundary hd).reg x)
  have hmem : a x ∈ I := by
    by_contra hnot
    have ha' : IsUnit ((v⁻¹).val x * boundarySection D x) :=
      IsLocalRing.notMem_maximalIdeal.mp hnot
    exact (isUnit_boundarySection h.snc.nc.isClosed hd).mp (IsUnit.mul_iff.mp ha').2 hx
  obtain ⟨q, hq⟩ := (hp _).mp hmem
  obtain ⟨s, hs, es⟩ := X.exists_regAt p
  obtain ⟨t, ht, et⟩ := X.exists_regAt q
  have eq : a x = (s * t) x := by rw [Pi.mul_apply, es, et, hq]
  have hm : p ∈ LogSch.divisorialSub X Dᶜ x := by
    rw [← es, LogSch.mem_divisorialSub X Dᶜ hs]
    filter_upwards [ha.eventuallyEq (hs.mul ht) eq] with y he hy
    have hunit : IsUnit (a y) :=
      (Pi.isUnit_iff.mp (v⁻¹).isUnit y).mul
        ((isUnit_boundarySection h.snc.nc.isClosed hd).mpr hy)
    rw [he, Pi.mul_apply] at hunit
    exact (IsUnit.mul_iff.mp hunit).1
  exact ⟨⟨p, hm⟩, hp⟩

set_option maxHeartbeats 1500000 in
/-- At a height-one boundary stalk, the generic Euler derivations
preserve the image of the maximal ideal in the function field. -/
theorem exists_stalk_euler (h : SNCN π D n) (x : X) (hx : x ∈ D)
    [(IsLocalRing.maximalIdeal (X.Os x)).IsPrincipal]
    (a b : Fin n → MonoidAt D x) (hb : ∀ j, X.toFn x (α D x (b j)) ≠ 0)
    (det : IsUnit (h.logCot.volume x (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j)))) :
    letI := π.spFn.toAlgebra
    ∃ T : Fin n → Derivation K X.Fn X.Fn,
      (∀ i j, T i (X.toFn x (α D x (a j)) / X.toFn x (α D x (b j))) =
        if i = j then X.toFn x (α D x (a j)) / X.toFn x (α D x (b j)) else 0) ∧
      ∀ i (z : X.Os x), z ∈ IsLocalRing.maximalIdeal (X.Os x) →
        ∃ w : X.Os x, w ∈ IsLocalRing.maximalIdeal (X.Os x) ∧ T i (X.toFn x z) = X.toFn x w := by
  let _ := π.spFn.toAlgebra
  obtain ⟨m, hm⟩ := exists_boundary_generator h x hx
  obtain ⟨T, hc, hs⟩ := exists_boundary_euler h x a b hb det
  refine ⟨T, hc, ?_⟩
  intro i z hz
  obtain ⟨w, hw, e⟩ := hs i m z ((hm z).mp hz)
  exact ⟨w, (hm w).mpr hw, e⟩

set_option maxHeartbeats 1300000 in
/-- A normalized graph hyperplane equation that is regular in the boundary
stalk is a unit there whenever the logarithmic determinant is a unit. -/
theorem stalk_graph_sum_unit [CharZero K] (h : SNCN π D n) (x : X) (hx : x ∈ D)
    [(IsLocalRing.maximalIdeal (X.Os x)).IsPrincipal]
    (a b : Fin n → MonoidAt D x) (hb : ∀ j, X.toFn x (α D x (b j)) ≠ 0)
    (det : IsUnit (h.logCot.volume x (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j))))
    (f : Fin n → X.Fn) (hf : ∀ j, f j ≠ 0)
    (eq : ∀ j, f j = X.toFn x (α D x (a j)) / X.toFn x (α D x (b j)))
    (s : Finset (Fin n → ℤ)) (e : Fin n → ℤ) (he : e ∈ s)
    (c : (Fin n → ℤ) → K) (hc : c e ≠ 0)
    (z : X.Os x)
    (hz : X.toFn x z =
        (∑ u ∈ s, π.spFn (c u) * (∏ j, f j ^ u j)) / (∏ j, f j ^ e j)) :
    IsUnit z := by
  classical
  let _ := π.spFn.toAlgebra
  let _ := (π.spOs x).toAlgebra
  let _ : IsScalarTower K (X.Os x) X.Fn :=
    .of_algebraMap_eq fun k => (π.toFn_spOs x k).symm
  let I := IsLocalRing.maximalIdeal (X.Os x)
  let W := (I.restrictScalars K).map (IsScalarTower.toAlgHom K (X.Os x) X.Fn).toLinearMap
  have mem (y : X.Fn) : y ∈ W ↔ ∃ w : X.Os x, w ∈ I ∧ X.toFn x w = y := Iff.rfl
  have proper : (1 : X.Fn) ∉ W := by
    intro h1
    obtain ⟨w, hw, ew⟩ := (mem _).mp h1
    have hw1 := X.toFn_injective x (ew.trans (map_one (X.toFn x)).symm)
    exact IsLocalRing.notMem_maximalIdeal.mpr (hw1.symm ▸ isUnit_one) hw
  obtain ⟨T, hcoord, hstable⟩ := exists_stalk_euler h x hx a b hb det
  have stable (i : Fin n) (y : X.Fn) (hy : y ∈ W) : T i y ∈ W := by
    obtain ⟨w, hw, rfl⟩ := (mem _).mp hy
    obtain ⟨v, hv, ev⟩ := hstable i w hw
    exact (mem _).mpr ⟨v, hv, ev.symm⟩
  have coord (i j : Fin n) : T i (f j) = if i = j then f j else 0 := by
    rw [eq j, hcoord]
  have hsum : (∑ u ∈ s, c u • (∏ j, f j ^ (u j - e j))) ∉ W := by
    refine normalized_sum_not_mem W (fun i => (T i).toLinearMap) stable
      (fun u : Fin n → ℤ => u - e) ?_
      (fun u => c u • (∏ j, f j ^ (u j - e j))) ?_ s ?_
    · intro u v huv
      simpa only [sub_add_cancel] using congrArg (fun w => w + e) huv
    · intro i u
      have leib (y w : X.Fn) : T i (y * w) = T i y * w + y * T i w := by
        rw [(T i).leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm w]
      rw [map_smul, euler_laurent_character f hf (T i).toLinearMap leib i
        (coord i) (fun j => u j - e j), smul_comm, Pi.sub_apply]
    · refine ⟨e, he, ?_⟩
      intro hmem
      apply proper
      simpa only [sub_self, zpow_zero, Finset.prod_const_one, smul_smul,
        inv_mul_cancel₀ hc, one_smul] using W.smul_mem (c e)⁻¹ hmem
  rw [graph_sum_eq_div f hf s e c] at hsum
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hmem
  apply hsum
  refine (mem _).mpr ⟨z, hmem, ?_⟩
  simp only [Algebra.smul_def]
  exact hz

attribute [local instance] logGenericModule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A prescribed monoid element has a logarithmic differential whose
values at the chosen point and at the generic point agree with both
descriptions of the form. -/
theorem monoid_log_form_at (π : X ⟶ Sp K) (D : Set X) (x : X)
    (m : MonoidAt D x) (hm : X.toFn x (α D x m) ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D (genericPoint X),
    (∀ r, u (KaehlerDifferential.D K X.Fn r) = logCotangent.dx π D (genericPoint X) r) →
    ∃ t : (logCotangent π D).Raw, (logCotangent π D).RegAt x t ∧
      t x = logCotangent.dlog π D x m ∧
      t (genericPoint X) = u (dlog K (X.toFn x (α D x m))) := by
  let _ := π.spFn.toAlgebra
  intro u hu
  obtain ⟨s, hs, he⟩ := (boundaryLog D).exists_regAt m
  have hr : X.RegAt x ((boundaryLog D).raw s) :=
    X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)
  have eg : X.toFn x (α D x m) = X.atGen ((boundaryLog D).raw s) := by
    rw [← hr.toFn, PrelogSh.raw_apply, he]
    rfl
  refine ⟨_, regAt_dlog π D hs, congrArg (logCotangent.dlog π D x) he, ?_⟩
  have ed : logCotangent.dx π D (genericPoint X) (X.toFn x (α D x m)) =
      X.toFn x (α D x m) • logCotangent.dlog π D (genericPoint X) (s (genericPoint X)) := by
    rw [eg]
    exact dx_α π D (s (genericPoint X))
  rw [dlog, map_smul, hu, ed, inv_smul_smul₀ hm]

/-- Two local sections of the same line bundle on an integral scheme
agree at a point if their values at the generic point agree. -/
theorem line_stalk_eq_of_generic {L : X.Line} {x : X} {s t : X.Raw}
    (hs : L.RegAt x s) (ht : L.RegAt x t) (he : X.atGen s = X.atGen t) :
    s x = t x := by
  obtain ⟨v, hv⟩ := L.exists_frame' x
  have h₁ := hv.frame_iff'.mp hs
  have h₂ := hv.frame_iff'.mp ht
  apply mul_left_cancel₀ (Pi.isUnit_iff.mp (v⁻¹).isUnit x).ne_zero
  apply X.toFn_injective x
  change X.toFn x (((v⁻¹).val * s) x) = X.toFn x (((v⁻¹).val * t) x)
  rw [h₁.toFn, h₂.toFn, map_mul, map_mul, he]

/-- A determinant section specified at the generic point has the expected
stalk value in any presentation by ratios from the boundary monoid. -/
theorem stalk_volume_eq_of_generic (h : SNCN π D n) (x : X)
    (a b : Fin n → MonoidAt D x)
    (ha : ∀ j, X.toFn x (α D x (a j)) ≠ 0)
    (hb : ∀ j, X.toFn x (α D x (b j)) ≠ 0)
    (f : Fin n → X.Fn)
    (eq : ∀ j, f j = X.toFn x (α D x (a j)) / X.toFn x (α D x (b j)))
    (s : X.Raw) (hs : (logCotangent π D).detLine.RegAt x s) :
    letI := π.spFn.toAlgebra
    ∀ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D (genericPoint X),
    (∀ r, u (KaehlerDifferential.D K X.Fn r) = logCotangent.dx π D (genericPoint X) r) →
    X.atGen s = (show X.Fn from h.logCot.volume (genericPoint X)
      (fun j => u (dlog K (f j)))) →
    s x = h.logCot.volume x
      (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j)) := by
  let _ := π.spFn.toAlgebra
  intro u hu he
  choose p hp ex eg using fun i => monoid_log_form_at π D x (a i) (ha i) u hu
  choose q hq fx fg using fun i => monoid_log_form_at π D x (b i) (hb i) u hu
  have reg (i : Fin n) : (logCotangent π D).RegAt x (p i - q i) :=
    ((logCotangent π D).sheets.regAtAddSubgroup x).sub_mem (hp i) (hq i)
  have hv := h.logCot.regAt_volume reg
  refine (line_stalk_eq_of_generic hs hv ?_).trans ?_
  · rw [he]
    apply congrArg (h.logCot.volume (genericPoint X))
    funext j
    rw [Pi.sub_apply, eg, fg, eq, dlog_div K (ha j) (hb j), map_sub]
  · apply congrArg (h.logCot.volume x)
    funext j
    rw [Pi.sub_apply, ex, fx]

end Q474.Geometry
