import Q476.CurveGenusOneAction

/-!
# Distinct generic coordinates when the pole moves

Moving the unique pole makes the image regular at the old pole. The
difference therefore retains the original pole, which in particular
justifies the secant formula in the function field.
-/

namespace Q476.CurveGenusOneAction

open AlgebraicCurve WeierstrassCurve CurveWeierstrassRelation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem image_regular (P : Place K F) (σ : F ≃ₐ[K] F)
    (moved : SemilinearAut.ofAlgAut σ • P ≠ P) {n : ℤ} {f : F}
    (hf : f ∈ LSpace (Finsupp.single P n)) : 0 ≤ P.ord (σ f) := by
  classical
  have image := (CurvePullback.mem_space_iff σ (Finsupp.single P n) f).mpr hf
  rw [SemilinearAut.smul_single] at image
  rcases mem_lSpace_iff_ord.mp image with zero | bound
  · simp [zero]
  · have h := bound P
    rwa [Finsupp.single_eq_of_ne moved.symm, neg_zero] at h

theorem ne_of_moved_place (P : Place K F) (σ : F ≃ₐ[K] F)
    (moved : SemilinearAut.ofAlgAut σ • P ≠ P) {n : ℤ} {f : F}
    (hf : f ∈ LSpace (Finsupp.single P n)) (pole : P.ord f < 0) : σ f ≠ f := by
  intro same
  have bound := image_regular P σ moved hf
  rw [same] at bound
  exact (not_lt_of_ge bound) pole

theorem x_ne_of_moved_place (P : Place K F) (σ : F ≃ₐ[K] F)
    (moved : SemilinearAut.ofAlgAut σ • P ≠ P) {x : F}
    (hx : x ∈ LSpace (Finsupp.single P 2)) (ox : P.ord x = -2) : σ x ≠ x :=
  ne_of_moved_place P σ moved hx (by omega)

theorem ord_image_sub (P : Place K F) (σ : F ≃ₐ[K] F)
    (moved : SemilinearAut.ofAlgAut σ • P ≠ P) {n : ℤ} {f : F}
    (hf : f ∈ LSpace (Finsupp.single P n)) (pole : P.ord f < 0) :
    P.ord (σ f - f) = P.ord f := by
  have bound := image_regular P σ moved hf
  have nf : f ≠ 0 := by
    rintro rfl
    simp at pole
  have ns : σ f ≠ 0 := by simpa only [map_zero] using σ.injective.ne nf
  have neg : P.ord (-f) = P.ord f := by
    simpa only [neg_smul, one_smul] using
      P.ord_smul_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) f
  rw [sub_eq_add_neg, add_comm, P.ord_add_eq_of_lt (neg_ne_zero.mpr nf) ns (by omega), neg]

theorem equation_image (σ : F ≃ₐ[K] F) {W : Affine K} {x y : F}
    (eq : (W.baseChange F).toAffine.Equation x y) :
    (W.baseChange F).toAffine.Equation (σ x) (σ y) := by
  rw [Affine.equation_iff] at eq ⊢
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at eq ⊢
  simpa only [map_add, map_mul, map_pow, σ.commutes] using congrArg σ eq

variable [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

theorem model_at_place (genus : genusFF K F = 1) (P : Place K F) :
    ∃ (W : Affine K) (x y : F), W.IsElliptic ∧
      (W.baseChange F).toAffine.Equation x y ∧
      IntermediateField.adjoin K ({x, y} : Set F) = ⊤ ∧
      x ∈ LSpace (Finsupp.single P 2) ∧ y ∈ LSpace (Finsupp.single P 3) ∧
      P.ord x = -2 ∧ P.ord y = -3 := by
  obtain ⟨x, y, nx, ny, hx, hy, ox, oy, gen⟩ := CurveGenusOneRR.generators genus P
  obtain ⟨c, hc, relation⟩ := expand_square P nx ny hx hy ox oy
    (CurveGenusOneRR.ell_single genus P 6 (by decide))
  have eq : ((equation c).baseChange F).toAffine.Equation (c 5 • x) (c 5 • y) := by
    simpa only [Algebra.smul_def] using scaled_equation c relation
  have generated : IntermediateField.adjoin K ({c 5 • x, c 5 • y} : Set F) = ⊤ := by
    simpa only [Algebra.smul_def] using scaled_generators hc gen
  have smooth := CurveWeierstrassSmooth.isElliptic (equation c) eq generated
    (CurveGenusOneRR.not_rational genus)
  exact ⟨(equation c).toAffine, c 5 • x, c 5 • y, smooth, eq, generated,
    (LSpace (Finsupp.single P 2)).smul_mem (c 5) hx,
    (LSpace (Finsupp.single P 3)).smul_mem (c 5) hy,
    (P.ord_smul_of_ne_zero hc x).trans ox, (P.ord_smul_of_ne_zero hc y).trans oy⟩

theorem moved_model (genus : genusFF K F = 1) (P : Place K F) (σ : F ≃ₐ[K] F)
    (moved : SemilinearAut.ofAlgAut σ • P ≠ P) :
    ∃ (W : Affine K) (x y : F), W.IsElliptic ∧
      (W.baseChange F).toAffine.Equation x y ∧
      (W.baseChange F).toAffine.Equation (σ x) (σ y) ∧
      IntermediateField.adjoin K ({x, y} : Set F) = ⊤ ∧
      σ x ≠ x ∧ σ y ≠ y ∧ P.ord (σ x - x) = -2 ∧ P.ord (σ y - y) = -3 := by
  obtain ⟨W, x, y, smooth, eq, gen, hx, hy, ox, oy⟩ := model_at_place genus P
  exact ⟨W, x, y, smooth, eq, equation_image σ eq, gen, x_ne_of_moved_place P σ moved hx ox,
    ne_of_moved_place P σ moved hy (by omega),
    (ord_image_sub P σ moved hx (by omega)).trans ox,
    (ord_image_sub P σ moved hy (by omega)).trans oy⟩

end Q476.CurveGenusOneAction
