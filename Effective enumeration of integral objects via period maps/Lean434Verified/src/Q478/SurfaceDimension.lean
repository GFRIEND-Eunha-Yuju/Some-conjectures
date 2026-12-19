import Q478.SurfaceCrossing
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Int.Field

/-!
# Dimensions of the surface and its conductor in §7

Evaluation at a section of a principal open gives the lower bound for its dimension.
For the hypersurface the lower bound comes from the actual conductor quotient, and
incomparability for its monic quadratic presentation gives the upper bound.
-/

noncomputable section

namespace Q478.Branch.Surface.Dimension

open Polynomial Crossing

private theorem dim_away_le {A : Type*} [CommRing A] (p : A) :
    ringKrullDim (Localization.Away p) ≤ ringKrullDim A := by
  refine Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap A (Localization.Away p))) ?_
  intro x y h
  exact (IsLocalization.orderEmbedding (.powers p) (Localization.Away p)).strictMono
    (show x.asIdeal < y.asIdeal from h)

private theorem dim_integral_le (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] : ringKrullDim B ≤ ringKrullDim A := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
  intro x y h
  exact Ideal.IsIntegral.under_lt_under (R := A) (show x.asIdeal < y.asIdeal from h)

section Relative

variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]

private theorem dim_open (p : R[X]) (a : R) (ha : IsUnit (eval a p)) :
    ringKrullDim (Localization.Away p) = ringKrullDim R + 1 := by
  refine le_antisymm ((dim_away_le p).trans_eq Polynomial.ringKrullDim_of_isNoetherianRing) ?_
  have hp : p ≠ 0 := fun h ↦ ha.ne_zero (by rw [h, eval_zero])
  have : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  let j := algebraMap R[X] (Localization.Away p)
  let f : Localization.Away p →+* R := IsLocalization.Away.lift p (g := evalRingHom a) ha
  have hj : Function.Injective j := IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have hn : j (X - C a) ≠ 0 := fun h ↦ X_ne_C a
    (sub_eq_zero.mp (hj (h.trans (map_zero j).symm)))
  have hf (q : R[X]) : f (j q) = eval a q :=
    IsLocalization.Away.lift_eq p (S := Localization.Away p) (g := evalRingHom a) ha q
  refine ringKrullDim_succ_le_of_surjective f ?_ (mem_nonZeroDivisors_of_ne_zero hn) ?_
  · exact fun x ↦ ⟨j (C x), by rw [hf, eval_C]⟩
  · rw [hf, eval_sub, eval_X, eval_C, sub_self]

private theorem dim_base : ringKrullDim (Base R) = ringKrullDim R + 1 :=
  dim_open R X 1 (by simp)

private theorem dim_punctured (h6 : IsUnit (6 : R)) :
    ringKrullDim (Punctured R) = ringKrullDim R + 1 :=
  dim_open R (X * (1 - X)) 3 (by simpa using at_three R (RingHom.id R) h6)

omit [IsNoetherianRing R] in
private theorem punct_domain : IsDomain (Punctured R) := by
  apply Localization.Away.isDomain
  refine mul_ne_zero X_ne_zero ?_
  intro h
  have he := congrArg (eval (0 : R)) h
  simp at he

/-- The open coefficient base `B` has both independent coordinates. -/
theorem coeff_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (Coeff R) = ringKrullDim R + 1 + 1 := by
  have := punct_domain R
  exact (dim_base (Punctured R)).trans (by rw [dim_punctured R h6])

/-- The two punctured lines in the normalization each contribute one dimension. -/
theorem normalization_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (YRing R) = ringKrullDim R + 1 + 1 := by
  have := punct_domain R
  have h : IsUnit (6 : Punctured R) := by simpa only [map_ofNat] using h6.map (punctConst R)
  exact (ringKrullDim_eq_of_ringEquiv (coverEquiv (Punctured R))).trans
    ((dim_punctured (Punctured R) h).trans (by rw [dim_punctured R h6]))

omit [IsNoetherianRing R] in
private theorem coord_ne : uX R - 3 ≠ 0 := by
  intro h
  have he : iX R (uCoord R - 3) = 0 := by rw [map_sub, map_ofNat]; exact h
  have hy := congrArg (ν R) he
  rw [ν_scalar, map_zero] at hy
  exact d_ne_zero R (congrArg QuadraticAlgebra.re hy)

/-- The original quotient, with both localizations and the monic equation in `z`. -/
theorem surface_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (XRing R) = ringKrullDim R + 1 + 1 := by
  have := punct_domain R
  have := cover_domain (Punctured R)
  have : IsDomain (XRing R) := (surfaceEquiv R h6).injective.isDomain (surfaceEquiv R h6)
  have : Algebra.IsIntegral (Coeff R) (XRing R) :=
    AdjoinRoot.isIntegral_of_monic (monic_X_pow_sub_C _ (by decide : 2 ≠ 0))
  refine le_antisymm ((dim_integral_le (Coeff R) (XRing R)).trans_eq (coeff_dim R h6)) ?_
  rw [← dim_base R]
  exact ringKrullDim_succ_le_of_surjective (restrictX R h6) (restrictX_surjective R h6)
    (mem_nonZeroDivisors_of_ne_zero (coord_ne R)) (by rw [map_sub, restrictX_u, map_ofNat, sub_self])

/-- The reduced conductor downstairs. -/
theorem center_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (XRing R ⧸ center R) = ringKrullDim R + 1 :=
  (ringKrullDim_eq_of_ringEquiv (curveEquiv R h6)).trans (dim_base R)

/-- The scheme-theoretic inverse image of the conductor in the normalization. -/
theorem upstairs_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (YRing R ⧸ Ideal.map (ν R) (center R)) = ringKrullDim R + 1 :=
  (ringKrullDim_eq_of_ringEquiv (upstairsEquiv R h6)).trans (dim_punctured R h6)

/-- The Jacobian scheme has the same dimension, including at the ramification point. -/
theorem jacobian_dim (h6 : IsUnit (6 : R)) :
    ringKrullDim (XRing R ⧸ jacobian R) = ringKrullDim R + 1 := by
  rw [ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical, radical_jacobian R h6,
    ← ringKrullDim_quotient, center_dim R h6]

/-- The conductor is the unique minimal prime over the single equation `u = 3`.
Consequently it has height exactly one, even on the arithmetic total space. -/
theorem center_height (h6 : IsUnit (6 : R)) : (center R).height = 1 := by
  have := punct_domain R
  have := cover_domain (Punctured R)
  have : IsDomain (XRing R) := (surfaceEquiv R h6).injective.isDomain (surfaceEquiv R h6)
  have hd : uX R - 3 ∈ center R := Ideal.subset_span (Set.mem_insert _ _)
  apply le_antisymm
  · apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {uX R - 3})
    refine ⟨⟨center_prime R h6, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)⟩, ?_⟩
    intro P hP _
    have hu : uX R - 3 ∈ P := hP.2 (Ideal.subset_span (Set.mem_singleton _))
    rw [center, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hu, hP.1.mem_of_pow_mem 2 ?_⟩
    rw [equation, sq (uX R - 3)]
    exact P.mul_mem_right _ (P.mul_mem_right _ hu)
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact fun h ↦ coord_ne R (Ideal.mem_bot.mp (h ▸ hd))

end Relative

private def residue (A : Type*) [CommRing A] : QuadraticAlgebra A 0 0 →+* A where
  toFun x := x.re
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by simp

section Stalks

variable (R : Type*) [CommRing R] (h6 : IsUnit (6 : R))

include h6 in
/-- The obstruction to dividing `z` by `u-3` is detected by the infinitesimal
coordinate `ε` over the conductor, with `z ↦ ε` and `ε² = 0`. -/
theorem denominator_mem_center (c : XRing R) (hc : uX R - 3 ∣ c * zX R) : c ∈ center R := by
  let f := (algebraMap (Base R) (QuadraticAlgebra (Base R) 0 0)).comp (restrictB R h6)
  let e : QuadraticAlgebra (Base R) 0 0 := QuadraticAlgebra.omega
  have hd : f (uCoord R - 3) = 0 := by simp [f, map_ofNat]
  let g : XRing R →+* QuadraticAlgebra (Base R) 0 0 := xLift _ _ f e (by
    rw [hd, show e ^ 2 = 0 by rw [sq e]; ext <;> simp [e]]
    simp)
  have hz : g (zX R) = e := xLift_z _ _ _ _ _
  have hs (b : Coeff R) : g (iX R b) = f b := xLift_scalar _ _ _ _ _ _
  have he : (residue (Base R)).comp g = restrictX R h6 := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change residue (Base R) (g (iX R b)) = restrictX R h6 (iX R b)
      rw [hs, restrictX, iX, xLift_scalar]
      rfl
    · change residue (Base R) (g (zX R)) = restrictX R h6 (zX R)
      rw [hz, restrictX_z]
      rfl
  have h0 : g (uX R - 3) = 0 := by
    rw [uX, map_sub, hs, map_ofNat, ← map_ofNat f, ← map_sub, hd]
  obtain ⟨b, hb⟩ := hc
  have h := congrArg g hb
  rw [map_mul g, map_mul g, h0, zero_mul, hz] at h
  rw [← kernelX R h6, RingHom.mem_ker, ← he]
  change (g c).re = 0
  simpa [e] using congrArg QuadraticAlgebra.im h

private theorem clear_local {D : Type*} [CommRing D] [IsDomain D] (P : Ideal D) [P.IsPrime]
    (hn : IsIntegrallyClosed (Localization.AtPrime P)) {d z : D} (hd : d ^ 2 ∣ z ^ 2) :
    ∃ c ∉ P, d ∣ c * z := by
  let j := algebraMap D (Localization.AtPrime P)
  have hv : j d ∣ j z := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0), ← map_pow, ← map_pow]
    exact map_dvd j hd
  have hm : j z ∈ (Ideal.span {d}).map j := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hv
  obtain ⟨c, hc, hm'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl
    (Localization.AtPrime P) _ _).mp hm
  exact ⟨c, hc, Ideal.mem_span_singleton.mp hm'⟩

include h6 in
/-- Every prime on the conductor, including its generic point, is nonnormal. -/
theorem nonnormal_at_center [IsDomain R] (P : Ideal (XRing R)) [P.IsPrime]
    (hp : center R ≤ P) : ¬ IsIntegrallyClosed (Localization.AtPrime P) := by
  have := punct_domain R
  have := cover_domain (Punctured R)
  have : IsDomain (XRing R) := (surfaceEquiv R h6).injective.isDomain (surfaceEquiv R h6)
  intro hn
  obtain ⟨c, hc, hd⟩ := clear_local P hn (d := uX R - 3) (z := zX R)
    ⟨1 - 4 * sX R, equation R⟩
  exact hc (hp (denominator_mem_center R h6 c hd))

end Stalks

/-- The surface, normalization and singular curve over every field of characteristic
other than two and three. -/
theorem field_dimensions (K : Type*) [Field K] (h6 : IsUnit (6 : K)) :
    ringKrullDim (XRing K) = 2 ∧ ringKrullDim (YRing K) = 2 ∧
    ringKrullDim (XRing K ⧸ jacobian K) = 1 ∧
    ringKrullDim (YRing K ⧸ Ideal.map (ν K) (center K)) = 1 := by
  rw [surface_dim K h6, normalization_dim K h6, jacobian_dim K h6, upstairs_dim K h6,
    ringKrullDim_eq_zero_of_field]
  norm_num

theorem rational_surface : ringKrullDim (XRing ℚ) = 2 :=
  (field_dimensions ℚ (by norm_num)).1

/-- Reduction modulo five survives the inversion of six. -/
theorem sixth_dim : ringKrullDim Sixth = 1 := by
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  have : IsDomain Sixth := Localization.Away.isDomain h6
  refine le_antisymm ((dim_away_le (6 : ℤ)).trans_eq
    (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField)) ?_
  let f : Sixth →+* ZMod 5 := IsLocalization.Away.lift (6 : ℤ)
    (g := Int.castRingHom (ZMod 5)) (by
      rw [show Int.castRingHom (ZMod 5) (6 : ℤ) = 1 by decide]
      exact isUnit_one)
  have hf : Function.Surjective f := fun x ↦ ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hi := IsLocalization.injective Sixth (powers_le_nonZeroDivisors_of_noZeroDivisors h6)
  have h5 : (5 : Sixth) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using hi.ne (show (5 : ℤ) ≠ 0 by norm_num)
  have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero h5)
    (by rw [map_ofNat]; decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rwa [ringKrullDim_eq_zero_of_field, zero_add] at h

/-- Absolute dimensions over the paper's `ℤ[1/6]`, including the base dimension. -/
theorem arithmetic_dimensions :
    ringKrullDim (XRing Sixth) = 3 ∧ ringKrullDim (YRing Sixth) = 3 ∧
    ringKrullDim (XRing Sixth ⧸ jacobian Sixth) = 2 ∧
    ringKrullDim (YRing Sixth ⧸ Ideal.map (ν Sixth) (center Sixth)) = 2 ∧
    (center Sixth).height = 1 := by
  have : IsDomain Sixth := Localization.Away.isDomain (by norm_num : (6 : ℤ) ≠ 0)
  have h6 : IsUnit (6 : Sixth) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Sixth) (6 : ℤ)
  rw [surface_dim Sixth h6, normalization_dim Sixth h6, jacobian_dim Sixth h6,
    upstairs_dim Sixth h6, center_height Sixth h6, sixth_dim]
  norm_num

end Q478.Branch.Surface.Dimension
