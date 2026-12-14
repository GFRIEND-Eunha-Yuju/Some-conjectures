import Q476.CurveSpecialize
import Q476.CurveGenusOneMoved
import Q476.CurveDifferencePole

/-! A genus-one automorphism either fixes a place and has order dividing
twelve, or acts on the Weierstrass model by a translation at every place. -/

namespace Q476.CurveGenusOneClass

open AlgebraicCurve AlgebraicCurve.SemilinearAut WeierstrassCurve
open Q476.CurveGenusOneAction Q476.CurvePointEval

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [Algebra.EssFiniteType K F] [IsAlgClosed K] [CharZero K] [DecidableEq K] [DecidableEq F]

theorem regular (D : Model K F) (σ : F ≃ₐ[K] F) (genus : genusFF K F = 1)
    (free : ∀ v : Place K F, (ofAlgAut σ)⁻¹ • v ≠ v)
    (hne : D.x ≠ σ D.x) (v : Place K F) :
    0 ≤ v.ord (CurveDifferenceFormula.xDiff (D.W.baseChange F).toAffine
      D.x D.y (σ D.x) (σ D.y)) := by
  apply v.ord_nonneg_of_mem
  have eqImage := equation_image σ D.eq
  by_cases origin : v = D.O
  · subst v
    obtain ⟨a, b, h, point, _, _⟩ := D.eval_finite _ (free D.O)
    obtain ⟨hx, hy⟩ := (CurveSpecialize.reads_apply D σ D.O a b h).mp point
    exact CurveDifferencePole.left D.O D.W D.eq eqImage hne D.ox D.oy hx.mem hy.mem
  obtain ⟨x, y, h, p, hx, hy⟩ := D.eval_finite v origin
  by_cases other : (ofAlgAut σ)⁻¹ • v = D.O
  · have ox : v.ord (σ D.x) = -2 := by rw [CurvePullback.ord_apply, other, D.ox]
    have oy : v.ord (σ D.y) = -3 := by rw [CurvePullback.ord_apply, other, D.oy]
    exact CurveDifferencePole.right v D.W D.eq eqImage hne ox oy hx.mem hy.mem
  obtain ⟨a, b, h', q, _, _⟩ := D.eval_finite _ other
  obtain ⟨ha, hb⟩ := (CurveSpecialize.reads_apply D σ v a b h').mp q
  apply CurveDifferenceFinite.xDiff_mem D.W D.eq eqImage hne hx hy ha hb
  by_contra! same
  obtain ⟨rfl, rfl⟩ := same
  exact free v (D.eval_injective genus (q.trans p.symm))

theorem free_translation (D : Model K F) (σ : F ≃ₐ[K] F)
    (genus : genusFF K F = 1) (free : ∀ v : Place K F, (ofAlgAut σ)⁻¹ • v ≠ v) :
    ∃ T : D.W.Point, ∀ v : Place K F,
      D.eval ((ofAlgAut σ)⁻¹ • v) = D.eval v + T := by
  let _ := D.elliptic
  have moved : ofAlgAut σ • D.O ≠ D.O := by
    intro same
    exact free D.O (by rw [← same, inv_smul_smul, same])
  have hne := (x_ne_of_moved_place D.O σ moved D.hx D.ox).symm
  letI : (D.W.baseChange F).toAffine.IsElliptic := by
    change (D.W.map (algebraMap K F)).IsElliptic
    infer_instance
  have hp := (D.W.baseChange F).toAffine.equation_iff_nonsingular.mp D.eq
  have hq := (D.W.baseChange F).toAffine.equation_iff_nonsingular.mp (equation_image σ D.eq)
  obtain ⟨T, add⟩ := CurveDifferenceConstant.exists_translation_of_xDiff D.W hp hq hne
    (regular D σ genus free hne)
  exact ⟨T, CurveSpecialize.specialize D σ hp hq T add (D.eval_injective genus) (free D.O)⟩

theorem dichotomy (D : Model K F) (σ : F ≃ₐ[K] F) (genus : genusFF K F = 1) :
    (∀ v : Place K F, (fun z => (ofAlgAut σ)⁻¹ • z)^[12] v = v) ∨
    ∃ T : D.W.Point, ∀ v : Place K F,
      D.eval ((ofAlgAut σ)⁻¹ • v) = D.eval v + T := by
  by_cases fixed : ∃ v : Place K F, (ofAlgAut σ)⁻¹ • v = v
  · obtain ⟨v, hv⟩ := fixed
    left
    rw [← map_inv] at hv ⊢
    exact place_twelfth genus v σ⁻¹ hv
  · exact Or.inr (free_translation D σ genus (fun v h => fixed ⟨v, h⟩))

end Q476.CurveGenusOneClass
