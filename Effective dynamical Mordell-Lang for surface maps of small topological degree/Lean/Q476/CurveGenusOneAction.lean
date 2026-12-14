import Q476.CurveGenusOneField
import Q476.CurvePullback
import Q476.CurveEllipticRing

/-!
# The stabilizer of the chosen point on a genus-one model

The six monomials spanning the space with poles bounded by six times
the chosen point lie in the coordinate algebra. A field automorphism
fixing that point and its inverse therefore preserve the coordinate
algebra of the Weierstrass model.
-/

namespace Q476.CurveGenusOneAction

open AlgebraicCurve Polynomial WeierstrassCurve
open WeierstrassCurve.Affine.CoordinateRing (mk)
open scoped Polynomial.Bivariate IntermediateField
open CurveWeierstrassRelation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem stable_space (P : Place K F) (σ : F ≃ₐ[K] F)
    (fixed : SemilinearAut.ofAlgAut σ • P = P) (n : ℤ) (f : F) :
    σ f ∈ LSpace (Finsupp.single P n) ↔ f ∈ LSpace (Finsupp.single P n) := by
  have transport := CurvePullback.mem_space_iff σ (Finsupp.single P n) f
  rwa [SemilinearAut.smul_single, fixed] at transport

private theorem eval_mem_range {W : Affine K} {x y : F}
    (ev : W.CoordinateRing →ₐ[K] F) (onX : ∀ p : K[X], ev (mk W (C p)) = aeval x p)
    (onY : ev (mk W Y) = y) (σ : F ≃ₐ[K] F) (hx : σ x ∈ ev.range) (hy : σ y ∈ ev.range) :
    ∀ z ∈ ev.range, σ z ∈ ev.range := by
  have polys : ∀ p : K[X], σ (aeval x p) ∈ ev.range := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ev.range.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
        map_mul, map_pow, σ.commutes]
      exact ev.range.mul_mem (ev.range.algebraMap_mem a) (ev.range.pow_mem hx n)
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  change σ (ev (p • (1 : W.CoordinateRing) + q • mk W Y)) ∈ ev.range
  rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one,
    map_add ev, map_mul ev, onX, onX, onY, map_add σ, map_mul σ]
  exact ev.range.add_mem (polys p) (ev.range.mul_mem (polys q) hy)

theorem coordinate_range_stable {W : Affine K} (P : Place K F) {x y : F}
    (ev : W.CoordinateRing →ₐ[K] F) (onX : ∀ p : K[X], ev (mk W (C p)) = aeval x p)
    (onY : ev (mk W Y) = y)
    (span : Submodule.span K (Set.range (monomials x y)) = LSpace (Finsupp.single P 6))
    (σ : F ≃ₐ[K] F) (fixed : SemilinearAut.ofAlgAut σ • P = P) (z : F) :
    σ z ∈ ev.range ↔ z ∈ ev.range := by
  have hx : x ∈ ev.range := ⟨mk W (C X), (onX X).trans (aeval_X x)⟩
  have hy : y ∈ ev.range := ⟨mk W Y, onY⟩
  have incl : LSpace (Finsupp.single P 6) ≤ ev.range.toSubmodule := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change monomials x y i ∈ ev.range
    fin_cases i
    · exact ev.range.one_mem
    · exact hx
    · exact hy
    · exact ev.range.pow_mem hx 2
    · exact ev.range.mul_mem hx hy
    · exact ev.range.pow_mem hx 3
  have xmem : x ∈ LSpace (Finsupp.single P 6) := by
    rw [← span]
    exact Submodule.subset_span ⟨1, rfl⟩
  have ymem : y ∈ LSpace (Finsupp.single P 6) := by
    rw [← span]
    exact Submodule.subset_span ⟨2, rfl⟩
  have inverse {f : F} (hf : f ∈ LSpace (Finsupp.single P 6)) : σ.symm f ∈ ev.range := by
    apply incl
    apply (stable_space P σ fixed 6 (σ.symm f)).mp
    rwa [σ.apply_symm_apply]
  constructor
  · intro hz
    have h := eval_mem_range ev onX onY σ.symm (inverse xmem) (inverse ymem) _ hz
    rwa [σ.symm_apply_apply] at h
  · exact eval_mem_range ev onX onY σ (incl ((stable_space P σ fixed 6 x).mpr xmem))
      (incl ((stable_space P σ fixed 6 y).mpr ymem)) z

theorem restrict_automorphism {A : Type*} [CommRing A] [Algebra K A]
    (ev : A →ₐ[K] F) (inj : Function.Injective ev)
    (σ : F ≃ₐ[K] F) (stable : ∀ z, σ z ∈ ev.range ↔ z ∈ ev.range) :
    ∃ e : A ≃ₐ[K] A, ∀ z, ev (e z) = σ (ev z) := by
  let restriction : ev.range ≃ₐ[K] ev.range := {
    toFun := fun z => ⟨σ z, (stable z).mpr z.property⟩
    invFun := fun z => ⟨σ.symm z, (stable _).mp (by rw [σ.apply_symm_apply]; exact z.property)⟩
    left_inv := fun z => Subtype.ext (σ.symm_apply_apply z)
    right_inv := fun z => Subtype.ext (σ.apply_symm_apply z)
    map_add' := fun x y => Subtype.ext (map_add σ (x : F) y)
    map_mul' := fun x y => Subtype.ext (map_mul σ (x : F) y)
    commutes' := fun a => Subtype.ext (σ.commutes a) }
  let embedding := AlgEquiv.ofInjective ev inj
  refine ⟨(embedding.trans restriction).trans embedding.symm, ?_⟩
  intro z
  exact congrArg (fun q : ev.range => (q : F))
    (embedding.apply_symm_apply (restriction (embedding z)))

/-- The model depends on the place alone. Every member of its stabilizer
restricts to a ground-field automorphism of this same affine coordinate ring. -/
theorem model_with_stabilizer [IsAlgClosed K] [CharZero K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (genus : genusFF K F = 1)
    (P : Place K F) :
    ∃ (W : Affine K) (ev : W.CoordinateRing →ₐ[K] F),
      W.IsElliptic ∧ Function.Injective ev ∧
      IntermediateField.adjoin K (ev.range : Set F) = ⊤ ∧
      ∀ σ : F ≃ₐ[K] F, SemilinearAut.ofAlgAut σ • P = P →
        ∃ e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing, ∀ z, ev (e z) = σ (ev z) := by
  obtain ⟨x, y, nx, ny, hx, hy, ox, oy, gen⟩ := CurveGenusOneRR.generators genus P
  have dim : ell (Finsupp.single P 6) = 6 := CurveGenusOneRR.ell_single genus P 6 (by decide)
  obtain ⟨c, hc, relation⟩ := expand_square P nx ny hx hy ox oy dim
  have eq : ((equation c).baseChange F).toAffine.Equation (c 5 • x) (c 5 • y) := by
    simpa only [Algebra.smul_def] using scaled_equation c relation
  have generated : IntermediateField.adjoin K ({c 5 • x, c 5 • y} : Set F) = ⊤ := by
    simpa only [Algebra.smul_def] using scaled_generators hc gen
  have smooth := CurveWeierstrassSmooth.isElliptic (equation c) eq generated
    (CurveGenusOneRR.not_rational genus)
  have xord : P.ord (c 5 • x) = -2 := (P.ord_smul_of_ne_zero hc x).trans ox
  have yord : P.ord (c 5 • y) = -3 := (P.ord_smul_of_ne_zero hc y).trans oy
  have span := span_monomials P (smul_ne_zero hc nx) (smul_ne_zero hc ny)
    ((LSpace (Finsupp.single P 2)).smul_mem (c 5) hx)
    ((LSpace (Finsupp.single P 3)).smul_mem (c 5) hy) xord yord dim
  have tr : Transcendental K (c 5 • x) := by
    intro alg
    have : FiniteDimensional K K⟮c 5 • x⟯ := IntermediateField.adjoin.finiteDimensional alg.isIntegral
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := K⟮c 5 • x⟯)).surjective
      ⟨c 5 • x, IntermediateField.mem_adjoin_simple_self K (c 5 • x)⟩
    have ax : algebraMap K F a = c 5 • x := congrArg (fun z : K⟮c 5 • x⟯ => (z : F)) ha
    rw [← ax, P.ord_algebraMap] at xord
    norm_num at xord
  obtain ⟨ev, onX, onY⟩ := CurveGenusOneField.coordinate_evaluation (equation c).toAffine eq
  have inj := CurveGenusOneField.coordinate_injective tr ev onX
  refine ⟨(equation c).toAffine, ev, smooth, inj, ?_, ?_⟩
  · apply top_unique
    rw [← generated]
    apply IntermediateField.adjoin.mono
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, (onX X).trans (aeval_X _)⟩, ⟨_, onY⟩⟩
  · intro σ fixed
    exact restrict_automorphism ev inj σ
      (coordinate_range_stable P ev onX onY span σ fixed)

private theorem comp_apply {A : Type*} [CommRing A] [Algebra K A]
    (e f : A ≃ₐ[K] A) (z : A) : (e * f) z = e (f z) := rfl

theorem coordinate_ring_twelfth [CharZero K] {W : Affine K} [W.IsElliptic]
    (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) :
    e ^ 12 = 1 := by
  obtain ⟨D, fixed, hx, hy⟩ := CurveEllipticRing.exists_variableChange e
  have powers (n : ℕ) :
      (e ^ n) (mk W (C X)) =
        algebraMap K W.CoordinateRing (((D ^ n).u : K) ^ 2) * mk W (C X) +
          algebraMap K W.CoordinateRing (D ^ n).r ∧
      (e ^ n) (mk W Y) =
        algebraMap K W.CoordinateRing (((D ^ n).u : K) ^ 3) * mk W Y +
          algebraMap K W.CoordinateRing (((D ^ n).u : K) ^ 2 * (D ^ n).s) * mk W (C X) +
          algebraMap K W.CoordinateRing (D ^ n).t := by
    induction n with
    | zero => simp [VariableChange.one_def]
    | succ n ih =>
      rw [pow_succ' e n, pow_succ' D n]
      simp only [comp_apply, ih.1, ih.2, VariableChange.mul_def, Units.val_mul,
        map_add, map_mul, map_pow, e.commutes, hx, hy]
      constructor <;> ring
  have h := powers 12
  rw [CurveElliptic.variableChange_twelfth fixed, VariableChange.one_def] at h
  simp only [Units.val_one, one_pow, mul_zero, map_zero, map_one, zero_mul, add_zero, one_mul] at h
  have constants (a : K) : Affine.CoordinateRing.mk W (C (C a)) =
      algebraMap K W.CoordinateRing a := by
    rw [IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
    rfl
  have polys (p : K[X]) : (e ^ 12) (mk W (C p)) = mk W (C p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, constants, AlgEquiv.commutes, h.1]
  apply AlgEquiv.ext
  intro z
  change (e ^ 12) z = z
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  simp only [Affine.CoordinateRing.smul, mul_one, map_mul, map_add, polys, h.2]

theorem stabilizer_twelfth [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    [Algebra.EssFiniteType K F] (genus : genusFF K F = 1) (P : Place K F)
    (σ : F ≃ₐ[K] F) (fixed : SemilinearAut.ofAlgAut σ • P = P) :
    σ ^ 12 = 1 := by
  obtain ⟨W, ev, smooth, _, gen, restrict⟩ := model_with_stabilizer genus P
  obtain ⟨e, intertwine⟩ := restrict σ fixed
  have powers (n : ℕ) (z : W.CoordinateRing) :
      (σ ^ n) (ev z) = ev ((e ^ n) z) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ' σ n, pow_succ' e n, comp_apply, comp_apply, ih, intertwine]
  have onRange : ∀ z ∈ (ev.range : Set F), (σ ^ 12) z = z := by
    rintro _ ⟨z, rfl⟩
    change (σ ^ 12) (ev z) = ev z
    rw [powers, coordinate_ring_twelfth e] <;> rfl
  apply AlgEquiv.ext
  intro z
  have member : z ∈ IntermediateField.adjoin K (ev.range : Set F) := by
    rw [gen]
    exact IntermediateField.mem_top
  change (σ ^ 12) z = z
  induction member using IntermediateField.adjoin_induction with
  | mem a ha => exact onRange a ha
  | algebraMap a => exact (σ ^ 12).commutes a
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

/-- Over the algebraically closed ground field the places are geometric points.
A fixed place forces the twelfth iterate to fix every place. -/
theorem place_twelfth [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    [Algebra.EssFiniteType K F] (genus : genusFF K F = 1) (P : Place K F)
    (σ : F ≃ₐ[K] F) (fixed : SemilinearAut.ofAlgAut σ • P = P) (Q : Place K F) :
    (fun R : Place K F => SemilinearAut.ofAlgAut σ • R)^[12] Q = Q := by
  have powers (n : ℕ) :
      (fun R : Place K F => SemilinearAut.ofAlgAut σ • R)^[n] Q =
        (SemilinearAut.ofAlgAut σ) ^ n • Q := by
    induction n with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  rw [powers, ← map_pow, stabilizer_twelfth genus P σ fixed, map_one, one_smul]

end Q476.CurveGenusOneAction
