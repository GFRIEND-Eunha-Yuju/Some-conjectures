import Q476.CurveGenusOneRR

/-!
# Identifying the function field of the Weierstrass model

The norm to the polynomial ring detects the kernel of evaluation at a
generic point with transcendental first coordinate. After taking fractions,
surjectivity follows from generation by the two coordinates.
-/

namespace Q476.CurveGenusOneField

open Polynomial WeierstrassCurve AlgebraicCurve
open WeierstrassCurve.Affine.CoordinateRing (mk)
open scoped Polynomial.Bivariate IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem coordinate_evaluation (W : Affine K) {x y : F}
    (eq : (W.baseChange F).toAffine.Equation x y) :
    ∃ ev : W.CoordinateRing →ₐ[K] F,
      (∀ p : K[X], ev (mk W (C p)) = aeval x p) ∧ ev (mk W Y) = y := by
  have root : W.polynomial.eval₂ (aeval x : K[X] →ₐ[K] F) y = 0 := by
    rw [Affine.equation_iff] at eq
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at eq
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_C, AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination eq
  refine ⟨AdjoinRoot.liftAlgHom W.polynomial (aeval x) y root, ?_, ?_⟩
  · intro p
    exact (AdjoinRoot.liftAlgHom_mk W.polynomial (aeval x) y root (C p)).trans (eval₂_C ..)
  · exact (AdjoinRoot.liftAlgHom_mk W.polynomial (aeval x) y root Y).trans (eval₂_X ..)

theorem coordinate_injective {W : Affine K} {x : F} (hx : Transcendental K x)
    (ev : W.CoordinateRing →ₐ[K] F) (onX : ∀ p : K[X], ev (mk W (C p)) = aeval x p) :
    Function.Injective ev := by
  apply (injective_iff_map_eq_zero ev).mpr
  intro z hz
  apply (Algebra.norm_eq_zero_iff_of_basis (Affine.CoordinateRing.basis W)).mp
  apply (transcendental_iff_injective.mp hx)
  rw [← onX, map_zero]
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  have h := Affine.CoordinateRing.coe_norm_smul_basis (W' := W) p q
  have factor : Affine.CoordinateRing.mk W (C p + C q * Y) =
      p • (1 : W.CoordinateRing) + q • Affine.CoordinateRing.mk W Y := by
    rw [map_add, map_mul, Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one]
  rw [map_mul, factor] at h
  refine (congrArg ev h).trans ?_
  rw [map_mul, hz, zero_mul]

theorem function_field_equiv (W : Affine K) {x y : F}
    (hx : Transcendental K x) (eq : (W.baseChange F).toAffine.Equation x y)
    (gen : IntermediateField.adjoin K ({x, y} : Set F) = ⊤) :
    ∃ e : W.FunctionField ≃ₐ[K] F,
      e (algebraMap W.CoordinateRing W.FunctionField (mk W (C X))) = x ∧
      e (algebraMap W.CoordinateRing W.FunctionField (mk W Y)) = y := by
  obtain ⟨ev, onX, onY⟩ := coordinate_evaluation W eq
  have inj := coordinate_injective hx ev onX
  let φ : W.FunctionField →ₐ[K] F := IsFractionRing.liftAlgHom inj
  have agrees (z : W.CoordinateRing) :
      φ (algebraMap W.CoordinateRing W.FunctionField z) = ev z :=
    IsFractionRing.lift_algebraMap (g := ev.toRingHom) inj z
  have ex : φ (algebraMap W.CoordinateRing W.FunctionField (mk W (C X))) = x := by
    rw [agrees, onX, aeval_X]
  have ey : φ (algebraMap W.CoordinateRing W.FunctionField (mk W Y)) = y :=
    (agrees _).trans onY
  have surj : Function.Surjective φ := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, ex⟩, ⟨_, ey⟩⟩
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩, ex, ey⟩

theorem exists_elliptic_function_field [IsAlgClosed K] [CharZero K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (genus : genusFF K F = 1) :
    ∃ W : Affine K, W.IsElliptic ∧ Nonempty (W.FunctionField ≃ₐ[K] F) := by
  obtain ⟨W, x, y, smooth, eq, gen⟩ := CurveGenusOneRR.exists_model_of_genus_one genus
  have tr : Transcendental K x := by
    intro alg
    have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional alg.isIntegral
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := K⟮x⟯)).surjective ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    have ax : algebraMap K F a = x := congrArg (fun z : K⟮x⟯ => (z : F)) ha
    apply CurveGenusOneRR.not_rational genus y
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ax ▸ (K⟮y⟯).algebraMap_mem a, IntermediateField.mem_adjoin_simple_self K y⟩
  obtain ⟨e, _, _⟩ := function_field_equiv W.toAffine tr eq gen
  exact ⟨W.toAffine, smooth, ⟨e⟩⟩

end Q476.CurveGenusOneField
