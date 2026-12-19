import Q478.ConeQuotient

/-!
# Normality descent and dimension of the affine quotient of §7

An integral fraction of invariant elements belongs to the cover when the cover is
normal. Clearing its invariant denominator then proves that the fraction is fixed.
Going up and incomparability give dimension equality without normality hypotheses.
Projection onto the open (a,b)-plane is integral and injective on coordinate rings.
This gives dimension three over the complex numbers and absolute dimension four
over the sixth ring. The closed vertex itself is integrally closed.
-/

noncomputable section

namespace Q478.Cone.QuotientModel

variable {L : Type*} [CommRing L]

private theorem normal_fixed {B : Type*} [CommRing B] [Algebra L B]
    [IsDomain B] [IsIntegrallyClosed B] (σ : B →ₐ[L] B) (A : Subalgebra L B)
    (fixed : ∀ y, y ∈ A ↔ σ y = y) : IsIntegrallyClosed A := by
  let K := FractionRing B
  let f : FractionRing A →ₐ[A] K := IsFractionRing.liftAlgHom (g := Algebra.ofId _ _)
    (show Function.Injective (algebraMap A K) from
      (IsFractionRing.injective B K).comp (show Function.Injective (algebraMap A B) from
        Subtype.val_injective))
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral B (f x) from (hx.map f).tower_top)
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have he : y * b.val.val = a.val := by
    apply IsFractionRing.injective B K
    have e := congrArg f h
    simp only [map_mul, f.commutes, ← hy] at e
    rw [map_mul]
    exact e
  have hb : b.val.val ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero b.property (Subtype.ext h0)
  have hfix : σ y = y := by
    apply mul_right_cancel₀ hb
    have e := congrArg σ he
    rw [map_mul, (fixed _).mp b.val.property, (fixed _).mp a.property] at e
    exact e.trans he.symm
  refine ⟨⟨y, (fixed _).mpr hfix⟩, f.injective ?_⟩
  exact (f.commutes ⟨y, (fixed _).mpr hfix⟩).trans hy

/-- Normality descends to this quotient, including the ramification locus. -/
theorem invariantRing_normal (s : L) [IsDomain (Cover s)] [IsIntegrallyClosed (Cover s)] :
    IsIntegrallyClosed (invariantRing s) :=
  normal_fixed (reflection s) (invariantRing s) (fun _ ↦ Iff.rfl)

private theorem dim_integral (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] : ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun {p q} h ↦ Ideal.IsIntegral.under_lt_under
    (R := A) (I := p.asIdeal) (J := q.asIdeal) h
  have hup : ∀ p q, f p < q → ∃ p', p < p' ∧ f p' = q := by
    intro p q h
    obtain ⟨I, hp, hI, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal p.asIdeal h.le
    have he : f ⟨I, hI⟩ = q := PrimeSpectrum.ext e
    exact ⟨⟨I, hI⟩, lt_of_le_of_ne hp (fun heq ↦ h.ne ((congrArg f heq).trans he)), he⟩
  refine le_antisymm ?_ (Order.krullDim_le_of_strictMono f hf)
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun q ↦ ?_
  obtain ⟨p, rfl⟩ := Algebra.IsIntegral.comap_surjective A B q
  exact (congrArg _ (Order.coheight_eq_of_strictMono f hf hup p).symm).le.trans
    (Order.coheight_le_krullDim p)

/-- The actual quotient and its cover have identical Krull dimensions. -/
theorem invariantRing_dim (s : L) : ringKrullDim (invariantRing s) = ringKrullDim (Cover s) := by
  have := cover_integral s
  exact dim_integral _ _

theorem quotient_dim : ringKrullDim QuotientRing = ringKrullDim (Cover parameter) :=
  invariantRing_dim parameter

open Polynomial

private theorem dim_upper (d : L) (B : Type*) [CommRing B] [Algebra L B]
    [IsLocalization.Away d B] : ringKrullDim B ≤ ringKrullDim L :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap L B))
    fun {p q} h ↦ (IsLocalization.orderEmbedding (Submonoid.powers d) B).strictMono
      (show p.asIdeal < q.asIdeal from h)

private theorem dim_cut [IsDomain L] (d : L[X]) (hd : constantCoeff d ≠ 0) :
    ringKrullDim (Localization.Away (constantCoeff d)) + 1 ≤
    ringKrullDim (Localization.Away d) := by
  let A := Localization.Away d
  let B := Localization.Away (constantCoeff d)
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors
    (show d ≠ 0 from fun e ↦ hd (e ▸ map_zero constantCoeff))
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A hm
  have hloc : IsLocalization ((Submonoid.powers d).map constantCoeff) B := by
    rw [Submonoid.map_powers]
    infer_instance
  have hs : Function.Surjective (constantCoeff : L[X] →+* L) := fun a ↦ ⟨C a, coeff_C_zero⟩
  refine ringKrullDim_succ_le_of_surjective _
    (IsLocalization.map_surjective_of_surjective (Submonoid.powers d) A B hs)
    (r := algebraMap L[X] A X) (mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (IsLocalization.injective A hm)).mpr X_ne_zero)) ?_
  rw [IsLocalization.map_eq, show constantCoeff (X : L[X]) = 0 from coeff_X_zero, map_zero]

private theorem dim_unit [IsDomain L] (d : L[X]) (h : IsUnit (constantCoeff d)) :
    ringKrullDim L + 1 ≤ ringKrullDim (Localization.Away d) := by
  let e : L ≃ₐ[L] Localization.Away (constantCoeff d) := IsLocalization.atUnits L _
    (show Submonoid.powers (constantCoeff d) ≤ IsUnit.submonoid L from
      Submonoid.powers_le.mpr h)
  rw [e.toRingEquiv.ringKrullDim]
  exact dim_cut _ h.ne_zero

abbrev Plane (L : Type*) [CommRing L] := L[X][X]

def planeDen (L : Type*) [CommRing L] : Plane L := denom (C X) X

private theorem den_const : constantCoeff (constantCoeff (planeDen L)) = denom (0 : L) 0 := by
  simp only [planeDen, denom, map_mul, map_add, map_pow, map_ofNat, map_sub, map_one,
    show constantCoeff (C (X : L[X])) = X from coeff_C_zero,
    show constantCoeff (X : L[X][X]) = 0 from coeff_X_zero,
    show constantCoeff (X : L[X]) = 0 from coeff_X_zero, map_zero]

private theorem dim_plane [IsDomain L] [IsNoetherianRing L] (h : IsUnit (denom (0 : L) 0)) :
    ringKrullDim (Localization.Away (planeDen L)) = ringKrullDim L + 1 + 1 := by
  have hu : IsUnit (constantCoeff (constantCoeff (planeDen L))) := by rw [den_const]; exact h
  apply le_antisymm
  · have e := dim_upper (planeDen L) (Localization.Away (planeDen L))
    unfold Plane at e
    rwa [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing] at e
  · exact (add_le_add_left (dim_unit _ hu) 1).trans (dim_cut _
      (fun e ↦ hu.ne_zero (by rw [e, map_zero])))

variable (s : L)

def planeMap : Plane L →+* Cover s :=
  eval₂RingHom (eval₂RingHom (algebraMap L (Cover s)) (coord s .a)) (coord s .b)

private theorem planeMap_den : planeMap s (planeDen L) = denom (coord s .a) (coord s .b) := by
  unfold planeDen denom
  simp only [map_mul, map_add, map_pow, map_ofNat, map_sub, map_one]
  simp [planeMap]

private theorem planeMap_unit : IsUnit (planeMap s (planeDen L)) := by
  rw [planeMap_den]
  exact isUnit_iff_exists_inv.mpr ⟨_, (coord_equations s).2.2.2⟩

abbrev OpenPlane (L : Type*) [CommRing L] := Localization.Away (planeDen L)

def projection : OpenPlane L →+* Cover s :=
  IsLocalization.Away.lift (planeDen L) (planeMap_unit s)

private theorem proj_eq (p : Plane L) : projection s (algebraMap (Plane L) (OpenPlane L) p) =
    planeMap s p := IsLocalization.Away.lift_eq _ _ _

private theorem exists_t {K : Type*} [Field K] [IsAlgClosed K] (u : K) :
    ∃ t, t * (1 - t) = u := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ 2 - (X - C u)) (by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · norm_num
    · rw [degree_X_pow]
      exact (degree_sub_le _ _).trans_lt (max_lt (by rw [degree_X]; norm_num)
        (degree_C_le.trans_lt (by norm_num))))
  simp only [IsRoot, eval_sub, eval_X, eval_C, eval_pow] at ht
  exact ⟨t, by linear_combination -ht⟩

private theorem lift_plane {K : Type*} [Field K] [IsAlgClosed K] (g : Plane L →+* K)
    (hg : g (planeDen L) ≠ 0) : ∃ f : Cover s →+* K, f.comp (planeMap s) = g := by
  let : Algebra L K := ((g.comp C).comp C).toAlgebra
  let a := g (C X)
  let b := g X
  obtain ⟨t, ht⟩ := exists_t (algebraMap L K s)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 + b^2) (by decide : 0 < 2)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 + 2*b^2) (by decide : 0 < 2)
  let x : Coord → K
    | .a => a
    | .b => b
    | .c => c
    | .d => d
    | .t => t
    | .w => (g (planeDen L))⁻¹
  have hx : equations (algebraMap L K s) x := by
    refine ⟨ht, hc, hd, ?_⟩
    simpa only [x, a, b, planeDen, denom, map_mul, map_add, map_pow, map_ofNat,
      map_sub, map_one] using mul_inv_cancel₀ hg
  let f := atSolution s x hx
  refine ⟨f.toRingHom, Polynomial.ringHom_ext ?_ ?_⟩
  · suffices he : (f.toRingHom.comp (planeMap s)).comp C = g.comp C from DFunLike.congr_fun he
    apply Polynomial.ringHom_ext
    · intro l
      simp only [RingHom.comp_apply, planeMap, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    · simp [planeMap, f, x, a]
  · simp [planeMap, f, x, b]

theorem projection_injective [IsDomain L] (h : IsUnit (denom (0 : L) 0)) :
    Function.Injective (projection s) := by
  let F := FractionRing (Plane L)
  let K := AlgebraicClosure F
  let g := (algebraMap F K).comp (algebraMap (Plane L) F)
  have hi : Function.Injective g := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  have hn : planeDen L ≠ 0 := by
    intro e
    apply h.ne_zero
    rw [← den_const, e, map_zero, map_zero]
  obtain ⟨f, hf⟩ := lift_plane s g ((map_ne_zero_iff _ hi).mpr hn)
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (planeDen L))
  intro p hp
  rw [proj_eq] at hp
  have he : g p = 0 := by rw [← hf, RingHom.comp_apply, hp, map_zero]
  rw [hi (he.trans (map_zero g).symm), map_zero]

private theorem integral_t {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (t : B) (u : A) (ht : t * (1 - t) = algebraMap A B u) : IsIntegral A t := by
  refine ⟨X ^ 2 - (X - C u), monic_X_pow_sub ((degree_sub_le _ _).trans_lt
    (max_lt (degree_X_le.trans_lt (by norm_num)) (degree_C_le.trans_lt (by norm_num)))), ?_⟩
  simp only [eval₂_sub, eval₂_X, eval₂_C, eval₂_pow]
  rw [← ht]
  ring

/-- All six generators are integral over the open plane. -/
theorem projection_integral : (projection s).IsIntegral := by
  let A := OpenPlane L
  let : Algebra A (Cover s) := (projection s).toAlgebra
  let j := algebraMap (Plane L) A
  have h (p : Plane L) : algebraMap A (Cover s) (j p) = planeMap s p := proj_eq s p
  have hc (l : L) : algebraMap A (Cover s) (j (C (C l))) = algebraMap L (Cover s) l := by
    rw [h]; simp [planeMap]
  have hi (p : Plane L) : IsIntegral A (planeMap s p) := h p ▸ isIntegral_algebraMap
  have ha : IsIntegral A (coord s .a) := by simpa [planeMap] using hi (C X)
  have hb : IsIntegral A (coord s .b) := by simpa [planeMap] using hi X
  obtain ⟨ht, hc', hd, hw⟩ := coord_equations s
  have hgen (i : Coord) : IsIntegral A (coord s i) := by
    cases i with
    | a => exact ha
    | b => exact hb
    | t => exact integral_t _ _ (ht.trans (hc s).symm)
    | c => exact IsIntegral.of_pow (by decide : 0 < 2) (hc'.symm ▸ (ha.pow 2).add (hb.pow 2))
    | d =>
      apply IsIntegral.of_pow (by decide : 0 < 2)
      rw [hd]
      have htwo : IsIntegral A (2 : Cover s) := by simpa using (isIntegral_natCast (R := A) (B := Cover s) 2)
      exact (ha.pow 2).add (htwo.mul (hb.pow 2))
    | w =>
      let w : A := IsLocalization.Away.invSelf (planeDen L)
      have e := congrArg (algebraMap A (Cover s))
        (show j (planeDen L) * w = 1 from IsLocalization.Away.mul_invSelf _)
      rw [map_mul, h, planeMap_den, map_one] at e
      have hu := (planeMap_den s) ▸ planeMap_unit s
      rw [hu.mul_right_inj.mp (hw.trans e.symm)]
      exact isIntegral_algebraMap
  intro y
  change IsIntegral A y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective L (relations s) y
  induction p using MvPolynomial.induction_on with
  | C l =>
    rw [MvPolynomial.algHom_C, ← hc]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hgen i)

/-- Dimension of the quotient over any Noetherian domain on which the vertex survives. -/
theorem invariantRing_dim_eq [IsDomain L] [IsNoetherianRing L]
    (h : IsUnit (denom (0 : L) 0)) :
    ringKrullDim (invariantRing s) = ringKrullDim L + 1 + 1 := by
  let : Algebra (OpenPlane L) (Cover s) := (projection s).toAlgebra
  have : FaithfulSMul (OpenPlane L) (Cover s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (projection_injective s h)
  have : Algebra.IsIntegral (OpenPlane L) (Cover s) := ⟨projection_integral s⟩
  rw [invariantRing_dim, ← dim_integral (OpenPlane L) (Cover s)]
  exact dim_plane h

private theorem dim_laurent (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    ringKrullDim (LaurentPolynomial R) = ringKrullDim R + 1 := by
  let B := LaurentPolynomial R
  apply le_antisymm
  · rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
    exact dim_upper X B
  · have hu : IsUnit ((evalRingHom (1 : R)) X) := by simp
    let f : B →+* R := IsLocalization.Away.lift X hu
    have he (p : R[X]) : f (algebraMap R[X] B p) = (evalRingHom (1 : R)) p :=
      IsLocalization.Away.lift_eq _ _ _
    have hs : Function.Surjective f := fun r ↦ ⟨algebraMap R[X] B (C r), by rw [he]; simp⟩
    refine ringKrullDim_succ_le_of_surjective f hs (r := algebraMap R[X] B (X - 1))
      (mem_nonZeroDivisors_of_ne_zero ?_) (by rw [he]; simp)
    apply (map_ne_zero_iff _ (IsLocalization.injective B
      (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero))).mpr
    simpa using (X_sub_C_ne_zero (1 : R))

/-- The geometric model of §7, including the fixed locus, has dimension three. -/
theorem complex_quotient_dim :
    ringKrullDim (invariantRing (LaurentPolynomial.T 1 : LaurentPolynomial ℂ)) = 3 := by
  have : IsNoetherianRing (LaurentPolynomial ℂ) := IsLocalization.isNoetherianRing
    (Submonoid.powers (X : ℂ[X])) _ inferInstance
  have h : IsUnit (denom (0 : LaurentPolynomial ℂ) 0) := by
    have e : IsUnit (denom (0 : ℂ) 0) := by norm_num [denom]
    simpa only [denom, map_mul, map_add, map_pow, map_zero, map_sub, map_ofNat, map_one]
      using e.map (algebraMap ℂ (LaurentPolynomial ℂ))
  rw [invariantRing_dim_eq _ h, dim_laurent, ringKrullDim_eq_zero_of_field]
  norm_num

open Q478.Branch in
theorem quotient_dim_eq : ringKrullDim QuotientRing = ringKrullDim sixthRing + 1 + 1 + 1 := by
  have : IsNoetherianRing sixthRing := is_noetherian_subring_closure _ (Set.finite_singleton _)
  have : IsNoetherianRing Laurent := IsLocalization.isNoetherianRing
    (Submonoid.powers (X : sixthRing[X])) _ inferInstance
  rw [invariantRing_dim_eq parameter vertex_denom_unit, dim_laurent]

open Q478.Branch

/-- Identify the subring defined by adjoining `1/6` with the localization at six. -/
theorem sixth_away : IsLocalization.Away (6 : ℤ) sixthRing := by
  apply IsLocalization.Away.mk
  · convert two_unit.mul three_unit using 1
    norm_num
  · let A := Localization.Away (6 : ℤ)
    have hu : IsUnit ((algebraMap ℤ ℚ) 6) := by norm_num
    let f : A →+* ℚ := IsLocalization.Away.lift 6 hu
    have hf (z : ℤ) : f (algebraMap ℤ A z) = z := IsLocalization.Away.lift_eq _ _ _
    have hr : sixthRing ≤ f.range := by
      apply Subring.closure_le.mpr
      refine Set.singleton_subset_iff.mpr ⟨IsLocalization.Away.invSelf (6 : ℤ), ?_⟩
      have e := congrArg f (IsLocalization.Away.mul_invSelf (S := A) (6 : ℤ))
      rw [map_mul, hf, map_one] at e
      norm_num at e
      exact (eq_div_iff (by norm_num : (6 : ℚ) ≠ 0)).mpr ((mul_comm _ _).trans e)
    intro y
    obtain ⟨x, hx⟩ := hr y.property
    obtain ⟨n, z, h⟩ := IsLocalization.Away.surj (6 : ℤ) x
    refine ⟨n, z, Subtype.ext ?_⟩
    have e := congrArg f h
    rw [map_mul, map_pow, hf, hf, hx] at e
    change (y : ℚ) * ((↑((6 : ℤ) : sixthRing) : ℚ)) ^ n = (↑((z : ℤ) : sixthRing) : ℚ)
    rw [Subring.coe_intCast, Subring.coe_intCast]
    exact e
  · intro a b h
    have : a = b := by simpa using h
    exact ⟨0, by rw [this]⟩

theorem sixth_dim : ringKrullDim sixthRing = 1 := by
  have := sixth_away
  refine le_antisymm ((dim_upper (6 : ℤ) sixthRing).trans_eq
    (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField)) ?_
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have hu : IsUnit ((algebraMap ℤ (ZMod 5)) 6) := by
    rw [show (algebraMap ℤ (ZMod 5)) 6 = 1 by decide]
    exact isUnit_one
  let f : sixthRing →+* ZMod 5 := IsLocalization.Away.lift 6 hu
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n, map_intCast f n⟩
  have h := ringKrullDim_succ_le_of_surjective f hs (r := 5)
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) (by rw [map_ofNat]; decide)
  exact (show (1 : WithBot ℕ∞) ≤ ringKrullDim (ZMod 5) + 1 by
    simpa using add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := ZMod 5)) 1).trans h

/-- Absolute dimension of the integral model over the sixth ring. -/
theorem arithmetic_quotient_dim : ringKrullDim QuotientRing = 4 := by
  rw [quotient_dim_eq, sixth_dim]
  norm_num

theorem vertex_ring_normal : IsIntegrallyClosed (QuotientRing ⧸ RingHom.ker vertexMap) := by
  have := sixth_away
  have : IsIntegrallyClosed sixthRing := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (6 : ℤ) ≠ 0))
  have : IsIntegrallyClosed Laurent := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := sixthRing)))
  exact IsIntegrallyClosed.of_equiv
    (RingHom.quotientKerEquivOfSurjective (f := vertexMap.toRingHom) vertexMap_surjective).symm

end Q478.Cone.QuotientModel
