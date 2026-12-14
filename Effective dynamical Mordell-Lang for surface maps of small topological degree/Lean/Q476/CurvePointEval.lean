import Q476.CurveGenusOneRR
import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed

/-! Evaluation of the genus-one Weierstrass coordinates at a place. -/

namespace Q476.CurvePointEval

open AlgebraicCurve WeierstrassCurve
open scoped Classical

structure Model (K F : Type*) [Field K] [Field F] [Algebra K F] where
  O : Place K F
  W : WeierstrassCurve.Affine K
  elliptic : W.IsElliptic
  x : F
  y : F
  hx : x ∈ LSpace (Finsupp.single O 2)
  hy : y ∈ LSpace (Finsupp.single O 3)
  ox : O.ord x = -2
  oy : O.ord y = -3
  eq : (W.baseChange F).toAffine.Equation x y
  gen : IntermediateField.adjoin K ({x, y} : Set F) = ⊤

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_model [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    [Algebra.EssFiniteType K F] (genus : genusFF K F = 1) (O : Place K F) :
    ∃ D : Model K F, D.O = O := by
  obtain ⟨x, y, nx, ny, hx, hy, ox, oy, gen⟩ := CurveGenusOneRR.generators genus O
  have dim : ell (Finsupp.single O 6) = 6 := CurveGenusOneRR.ell_single genus O 6 (by decide)
  obtain ⟨c, hc, relation⟩ :=
    CurveWeierstrassRelation.expand_square O nx ny hx hy ox oy dim
  have eq : ((CurveWeierstrassRelation.equation c).baseChange F).toAffine.Equation
      (c 5 • x) (c 5 • y) := by
    simpa only [Algebra.smul_def] using CurveWeierstrassRelation.scaled_equation c relation
  have generated : IntermediateField.adjoin K ({c 5 • x, c 5 • y} : Set F) = ⊤ := by
    simpa only [Algebra.smul_def] using CurveWeierstrassRelation.scaled_generators hc gen
  have smooth := CurveWeierstrassSmooth.isElliptic (CurveWeierstrassRelation.equation c)
    eq generated (CurveGenusOneRR.not_rational genus)
  exact ⟨⟨O, (CurveWeierstrassRelation.equation c).toAffine, smooth, c 5 • x, c 5 • y,
    (LSpace (Finsupp.single O 2)).smul_mem _ hx, (LSpace (Finsupp.single O 3)).smul_mem _ hy,
    (O.ord_smul_of_ne_zero hc x).trans ox, (O.ord_smul_of_ne_zero hc y).trans oy,
    eq, generated⟩, rfl⟩

theorem specialize_equation {W : WeierstrassCurve.Affine K} {x y : F}
    (eq : (W.baseChange F).toAffine.Equation x y) {v : Place K F} {a b : K}
    (hx : v.HasValue x a) (hy : v.HasValue y b) : W.Equation a b := by
  rw [WeierstrassCurve.Affine.equation_iff] at eq ⊢
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at eq
  have left := ((hy.pow 2).add (((v.hasValue_algebraMap W.a₁).mul hx).mul hy)).add
    ((v.hasValue_algebraMap W.a₃).mul hy)
  have right := (((hx.pow 3).add ((v.hasValue_algebraMap W.a₂).mul (hx.pow 2))).add
    ((v.hasValue_algebraMap W.a₄).mul hx)).add (v.hasValue_algebraMap W.a₆)
  rw [eq] at left
  exact left.unique right

namespace Model

variable (D : Model K F)

theorem x_ne_zero : D.x ≠ 0 := by
  intro h
  have e := D.ox
  rw [h, D.O.ord_zero] at e
  omega

theorem y_ne_zero : D.y ≠ 0 := by
  intro h
  have e := D.oy
  rw [h, D.O.ord_zero] at e
  omega

theorem x_regular (v : Place K F) (hv : v ≠ D.O) : D.x ∈ v.toValuationSubring := by
  apply (v.mem_iff_ord_nonneg D.x_ne_zero).mpr
  have h := (mem_lSpace_iff_ord.mp D.hx).resolve_left D.x_ne_zero v
  rwa [Finsupp.single_eq_of_ne hv, neg_zero] at h

theorem y_regular (v : Place K F) (hv : v ≠ D.O) : D.y ∈ v.toValuationSubring := by
  apply (v.mem_iff_ord_nonneg D.y_ne_zero).mpr
  have h := (mem_lSpace_iff_ord.mp D.hy).resolve_left D.y_ne_zero v
  rwa [Finsupp.single_eq_of_ne hv, neg_zero] at h

variable [IsAlgClosed K] [IsCurveOver K F]

theorem finite_point (v : Place K F) (hv : v ≠ D.O) :
    ∃ q : D.W.Point, ∃ a b : K, ∃ h : D.W.Nonsingular a b,
      q = .some a b h ∧ v.HasValue D.x a ∧ v.HasValue D.y b := by
  have rat : v.IsRational :=
    (Place.isRational_iff_deg_eq_one v).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  obtain ⟨a, ha, _⟩ := v.exists_hasValue_of_surjective rat (D.x_regular v hv)
  obtain ⟨b, hb, _⟩ := v.exists_hasValue_of_surjective rat (D.y_regular v hv)
  let _ : D.W.IsElliptic := D.elliptic
  have smooth : D.W.Nonsingular a b :=
    D.W.equation_iff_nonsingular.mp (specialize_equation D.eq ha hb)
  exact ⟨.some a b smooth, a, b, smooth, rfl, ha, hb⟩

noncomputable def eval (v : Place K F) : D.W.Point :=
  if hv : v = D.O then 0 else Classical.choose (D.finite_point v hv)

@[simp] theorem eval_origin : D.eval D.O = 0 := by
  simp [eval]

theorem eval_finite (v : Place K F) (hv : v ≠ D.O) :
    ∃ a b : K, ∃ h : D.W.Nonsingular a b,
      D.eval v = .some a b h ∧ v.HasValue D.x a ∧ v.HasValue D.y b := by
  rw [eval, dite_eq_right hv]
  exact Classical.choose_spec (D.finite_point v hv)

@[simp] theorem eval_eq_zero_iff (v : Place K F) : D.eval v = 0 ↔ v = D.O := by
  by_cases hv : v = D.O
  · simp [hv]
  obtain ⟨a, b, h, e, _, _⟩ := D.eval_finite v hv
  rw [e]
  exact iff_of_false (WeierstrassCurve.Affine.Point.some_ne_zero h) hv

omit [IsAlgClosed K] [IsCurveOver K F] in
private theorem single_mono (P : Place K F) {m n : ℤ} (h : m ≤ n) :
    LSpace (Finsupp.single P m) ≤ LSpace (Finsupp.single P n) := by
  apply lSpace_mono
  intro v
  by_cases hv : v = P
  · subst v
    simpa using h
  · simp [Finsupp.single_eq_of_ne hv]

omit [IsAlgClosed K] [IsCurveOver K F] in
private theorem constant_two (P : Place K F) (a : K) :
    algebraMap K F a ∈ LSpace (Finsupp.single P 2) := by
  apply single_mono P (m := 0) (n := 2) (by decide)
  rw [Finsupp.single_zero]
  exact algebraMap_mem_lSpace_zero a

omit [IsAlgClosed K] [IsCurveOver K F] in
private theorem two_zeros {P v w : Place K F} (hv : v ≠ P) (hw : w ≠ P)
    (distinct : v ≠ w) {f : F} {a : K}
    (hf : f ∈ LSpace (Finsupp.single P 3)) (h₁ : v.HasValue f a) (h₂ : w.HasValue f a) :
    f - algebraMap K F a ∈
      LSpace (Finsupp.single P 3 - Finsupp.single v 1 - Finsupp.single w 1) := by
  have hf' : f - algebraMap K F a ∈ LSpace (Finsupp.single P 3) :=
    Submodule.sub_mem _ hf (single_mono P (m := 2) (n := 3) (by decide) (constant_two P a))
  have first := mem_lSpace_sub_single_of_hasValue_zero v hf' (Finsupp.single_eq_of_ne hv)
    (by simpa only [sub_self] using h₁.sub (v.hasValue_algebraMap a))
  apply mem_lSpace_sub_single_of_hasValue_zero w first
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hw,
      Finsupp.single_eq_of_ne distinct.symm, sub_zero]
  · simpa only [sub_self] using h₂.sub (w.hasValue_algebraMap a)

variable [Algebra.EssFiniteType K F]

/-- Two distinct finite places with identical coordinates would give two
independent sections of the degree-one divisor 3O-v-w. -/
theorem eq_of_values (genus : genusFF K F = 1) {v w : Place K F}
    (hv : v ≠ D.O) (hw : w ≠ D.O) {a b : K}
    (vx : v.HasValue D.x a) (vy : v.HasValue D.y b)
    (wx : w.HasValue D.x a) (wy : w.HasValue D.y b) : v = w := by
  by_contra distinct
  let E : Divisor K F := Finsupp.single D.O 3 - Finsupp.single v 1 - Finsupp.single w 1
  have degree : E.degree = 1 := by
    simp [E, map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
    <;> norm_num
  have dim : Module.finrank K (LSpace E) = 1 := by
    have h := CurveGenusOneRR.ell_degree genus E degree.ge
    change ell E = 1
    omega
  have xmem : D.x - algebraMap K F a ∈ LSpace E :=
    two_zeros hv hw distinct (single_mono D.O (m := 2) (n := 3) (by decide) D.hx) vx wx
  have ymem : D.y - algebraMap K F b ∈ LSpace E := two_zeros hv hw distinct D.hy vy wy
  have nz : (⟨D.x - algebraMap K F a, xmem⟩ : LSpace E) ≠ 0 := by
    intro h
    have e : D.x - algebraMap K F a = 0 := congrArg Subtype.val h
    have o := D.ox
    rw [sub_eq_zero.mp e, D.O.ord_algebraMap] at o
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).mp dim
    ⟨D.y - algebraMap K F b, ymem⟩
  have relation : c • (D.x - algebraMap K F a) = D.y - algebraMap K F b :=
    congrArg Subtype.val hc
  have low : D.y ∈ LSpace (Finsupp.single D.O 2) := by
    have h := (LSpace (Finsupp.single D.O 2)).smul_mem c
      (Submodule.sub_mem _ D.hx (constant_two D.O a))
    rw [relation] at h
    have he := Submodule.add_mem _ h (constant_two D.O b)
    rwa [sub_add_cancel] at he
  have bound := (mem_lSpace_iff_ord.mp low).resolve_left D.y_ne_zero D.O
  rw [Finsupp.single_eq_same, D.oy] at bound
  omega

theorem eval_injective (genus : genusFF K F = 1) : Function.Injective D.eval := by
  intro v w h
  by_cases hv : v = D.O
  · subst v
    exact ((D.eval_eq_zero_iff w).mp (h.symm.trans D.eval_origin)).symm
  by_cases hw : w = D.O
  · subst w
    exact (D.eval_eq_zero_iff v).mp (h.trans D.eval_origin)
  obtain ⟨a, b, hp, ep, vx, vy⟩ := D.eval_finite v hv
  obtain ⟨c, d, hq, eq, wx, wy⟩ := D.eval_finite w hw
  rw [ep, eq, WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact D.eq_of_values genus hv hw vx vy wx wy

end Model
end Q476.CurvePointEval
