import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.AlgebraicGeometry.Properties

/-!
Clearing the poles of a quotient of sections. The regularity loci of
the successive powers form an increasing open cover of the points of
codimension one. Noetherianity gives a single exponent and normality
extends the resulting rational section across the remaining points.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

open IsDiscreteValuationRing in
private theorem dvr_clear {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {s t a : R} (ht : t ≠ 0) (h : IsUnit s → t ∣ a) :
    ∃ n : ℕ, t ∣ s ^ n * a := by
  by_cases hs : IsUnit s
  · exact ⟨0, dvd_mul_of_dvd_right (h hs) _⟩
  refine ⟨(addVal R t).toNat, dvd_mul_of_dvd_left ?_ a⟩
  have hfin : addVal R t ≠ ⊤ := mt addVal_eq_top_iff.mp ht
  rw [← addVal_le_iff_dvd, addVal_pow, nsmul_eq_mul, ENat.natCast_toNat hfin]
  exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.mpr
    (mt addVal_eq_zero_iff.mp hs))

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  {L M A : X.Line} {s t a : X.Raw}

private theorem section_toFn_ne_zero (ht : M.Reg t) (ht0 : X.atGen t ≠ 0) (x : X) :
    X.toFn x (t x) ≠ 0 := by
  rw [(ht x).toFn]
  exact mul_ne_zero (M.coeff_ne_zero x) ht0

private theorem quotient_coeff (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a)
    (n : ℕ) (x : X) :
    (L ^ n * A / M).coeff x * (X.atGen s ^ n * X.atGen a / X.atGen t) =
      X.toFn x (s x ^ n * a x) / X.toFn x (t x) := by
  rw [coeff_div, coeff_mul, coeff_pow, div_mul_div_comm, mul_mul_mul_comm, ← mul_pow,
    map_mul, map_pow, (hs x).toFn, (ha x).toFn, (ht x).toFn]

/-- In the stalk framing, regularity of the rational quotient is exactly
divisibility of the numerator by the denominator. -/
theorem regular_pow_mul_div_iff (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a)
    (ht0 : X.atGen t ≠ 0) (n : ℕ) (x : X) :
    (L ^ n * A / M).Regular x (X.atGen s ^ n * X.atGen a / X.atGen t) ↔
      t x ∣ s x ^ n * a x := by
  rw [Regular, quotient_coeff hs ht ha]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, X.toFn_injective x ?_⟩
    rw [map_mul _ (t x) r, mul_comm (X.toFn x (t x))]
    exact ((eq_div_iff (section_toFn_ne_zero ht ht0 x)).mp hr).symm
  · rintro ⟨r, hr⟩
    refine ⟨r, (eq_div_iff (section_toFn_ne_zero ht ht0 x)).mpr ?_⟩
    rw [hr, map_mul, mul_comm]

private theorem uniform_dvr_clear (π : X ⟶ Sp k) [Smooth π] [QuasiCompact π]
    (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a) (ht0 : X.atGen t ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsDiscreteValuationRing (X.Os x) →
      IsUnit (s x) → t x ∣ a x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : X, IsDiscreteValuationRing (X.Os x) → t x ∣ s x ^ n * a x := by
  have := isNoetherian_of_finiteType π
  let U (n : ℕ) := {x : X | t x ∣ s x ^ n * a x}
  have op (n : ℕ) : IsOpen (U n) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact ((regular_pow_mul_div_iff hs ht ha ht0 n x).mpr hx).eventually.mono
      fun y hy => (regular_pow_mul_div_iff hs ht ha ht0 n y).mp hy
  have mono : Monotone U := by
    intro m n hmn x hx
    exact dvd_trans hx (mul_dvd_mul_right (pow_dvd_pow (s x) hmn) (a x))
  let Z := {x : X | IsDiscreteValuationRing (X.Os x)}
  have cover : Z ⊆ ⋃ n, U n := by
    intro x hx
    have : IsDiscreteValuationRing (X.Os x) := hx
    have := π.isDomain_os x
    have hc : Order.coheight x = 1 := by
      apply WithBot.coe_injective
      rw [← ringKrullDim_stalk_eq_coheight, WithBot.coe_one]
      exact IsDiscreteValuationRing.ringKrullDim_eq_one (X.Os x)
    have hn : t x ≠ 0 := fun e => section_toFn_ne_zero ht ht0 x (by rw [e, map_zero])
    exact Set.mem_iUnion.mpr (dvr_clear hn (h x hc hx))
  obtain ⟨n, hn⟩ := (NoetherianSpace.isCompact Z).elim_directed_cover U op cover mono.directed_le
  exact ⟨n + 1, Nat.succ_pos _, fun _ hx => mono (Nat.le_succ n) (hn hx)⟩

/-- For a nonzero denominator, codimension-one divisibility off the
zero locus of s suffices to produce the actual quotient section. -/
theorem exists_dominating_section (π : X ⟶ Sp k) [Smooth π] [QuasiCompact π]
    (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a) (ht0 : X.atGen t ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsDiscreteValuationRing (X.Os x) →
      IsUnit (s x) → t x ∣ a x) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : X.Raw, (L ^ n * A / M).Reg r ∧
      X.atGen r = X.atGen s ^ n * X.atGen a / X.atGen t ∧
      ∀ x : X, t x * r x = s x ^ n * a x := by
  obtain ⟨n, hn, hd⟩ := uniform_dvr_clear π hs ht ha ht0 h
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hall : ∀ x : X, (L ^ n * A / M).Regular x
      (X.atGen s ^ n * X.atGen a / X.atGen t) := by
    intro x
    have : IsNoetherianRing (X.Os x) := (inferInstance : IsNoetherianRing (X.presheaf.stalk x))
    have := normal_of_smooth π x
    exact .of_dvr fun y _ hy => (regular_pow_mul_div_iff hs ht ha ht0 n y).mpr (hd y hy)
  obtain ⟨r, hr, he⟩ := regular_everywhere_iff.mp hall
  refine ⟨n, hn, r, hr, he, fun x => X.toFn_injective x ?_⟩
  rw [map_mul, (hr x).toFn, he, quotient_coeff hs ht ha, mul_comm, div_mul_cancel₀ _
    (section_toFn_ne_zero ht ht0 x)]

theorem eff_pow_mul_div_of_dvr (π : X ⟶ Sp k) [Smooth π] [QuasiCompact π]
    (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a)
    (hs0 : X.atGen s ≠ 0) (ht0 : X.atGen t ≠ 0) (ha0 : X.atGen a ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsDiscreteValuationRing (X.Os x) →
      IsUnit (s x) → t x ∣ a x) :
    ∃ n : ℕ, 0 < n ∧ Eff (L ^ n * A / M) := by
  obtain ⟨n, hn, r, hr, he, -⟩ := exists_dominating_section π hs ht ha ht0 h
  refine ⟨n, hn, eff_iff_regular.mpr ⟨X.atGen r, ?_, fun x => (hr x).regular⟩⟩
  rw [he]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) ha0) ht0

theorem eff_pow_mul_div_of_coheight_one (π : X ⟶ Sp k) [Smooth π] [QuasiCompact π]
    (hs : L.Reg s) (ht : M.Reg t) (ha : A.Reg a)
    (hs0 : X.atGen s ≠ 0) (ht0 : X.atGen t ≠ 0) (ha0 : X.atGen a ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsUnit (s x) → t x ∣ a x) :
    ∃ n : ℕ, 0 < n ∧ Eff (L ^ n * A / M) :=
  eff_pow_mul_div_of_dvr π hs ht ha hs0 ht0 ha0 (fun x hx _ => h x hx)

theorem eff_pow_div_of_coheight_one (π : X ⟶ Sp k) [Smooth π] [QuasiCompact π]
    (hs : L.Reg s) (ht : M.Reg t) (hs0 : X.atGen s ≠ 0) (ht0 : X.atGen t ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsUnit (s x) → IsUnit (t x)) :
    ∃ n : ℕ, 0 < n ∧ Eff (L ^ n / M) := by
  have ha : (1 : X.Line).Reg (1 : X.Raw) := reg_one _
  obtain ⟨n, hn, he⟩ := eff_pow_mul_div_of_coheight_one π hs ht ha hs0 ht0
    (by rw [map_one]; exact one_ne_zero) (fun x hx hu => (h x hx hu).dvd)
  exact ⟨n, hn, by simpa only [mul_one] using he⟩

end Q474.Geometry
