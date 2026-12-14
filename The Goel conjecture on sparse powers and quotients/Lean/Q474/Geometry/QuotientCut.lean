import Q474.Geometry.QuotientOpen
import Q474.Decision.GraphIsolation
import Q474.EffectiveGap

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {X Y : Scheme.{0}} {π : X ⟶ Sp K}

theorem patch_ratio (b : ProjectiveEmbedding π) (x : X.pt K) (k j : Fin b.n)
    (hx : x.support ∈ (b.patch k).U) :
    (b.j.pt x).eval (PSpace.X (b.index k)) ≠ 0 ∧
    (b.j.pt x).eval (PSpace.X (b.index j)) / (b.j.pt x).eval (PSpace.X (b.index k)) =
      (b.patch k).ev x j := by
  have h := ProjectiveEmbedding.mem_patch_iff.mp hx
  have hn := ((PSpace.isUnit_eval_X (b.j.pt x) (b.index k)).mpr h).ne_zero
  refine ⟨hn, (div_eq_iff hn).mpr ?_⟩
  rw [ProjectiveEmbedding.patch_ev hx, Function.comp_apply, mul_comm]
  exact ((PSpace.rep_eval_X (b.j.pt x)).mul_normVec h (b.index j)).symm

def quotientCut (rel : List Rational.Code) (t : ℤ) (d W C : ℕ) : ℕ :=
  cutoff (fieldScale rel * (d + t.toNat + (-t).toNat)) (fieldScale rel * (d * (W + C)))

open OAI.NumberTheory.Transcendence.Effective

theorem effective_fieldScale : Eff fieldScale :=
  eff_iff_computable.mpr fieldScale_primrec.to_comp

theorem effective_quotientCut :
    Can (INPUT (rel : List Rational.Code) (t : ℤ) (d W C : ℕ),
      getE (quotientCut rel t d W C)) := by
  eff_intro rel t d W C
  eff_have : getE (fieldScale rel)
  · eff_apply effective_fieldScale rel
    eff
  unfold quotientCut cutoff
  eff

theorem quotientCut_correct {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (b : ProjectiveEmbedding π) (x : X.pt K) (k j : Fin b.n)
    (hx : x.support ∈ (b.patch k).U)
    (u : K) (hu : Function.Injective (fun m : ℕ => u ^ m))
    (t : ℤ) (d W C m : ℕ) (hm : 0 < m)
    (he : (b.patch k).ev x j = ((m : K) ^ t.toNat / (m : K) ^ (-t).toNat) * u ^ m)
    (hb : projectiveHeight (fun i => (b.j.pt x).eval (PSpace.X i)) ≤
      (d : ℝ) * (Real.log m + W + C)) :
    m ≤ quotientCut rel t d W C := by
  letI := Fintype.ofEquiv (Fin b.n) b.index
  obtain ⟨hn, hv⟩ := patch_ratio b x k j hx
  have hs := fieldScale_correct hgen ha hr u hu
  refine orbit_prefix (fun i => (b.j.pt x).eval (PSpace.X i)) (b.index j) (b.index k)
    hn u (m : K) (Nat.cast_ne_zero.mpr hm.ne') m t.toNat (-t).toNat (hv.trans he)
    (time_height m hm).le d ((d : ℝ) * (W + (C : ℝ))) (fieldScale rel)
    (by exact_mod_cast fieldScale_pos hgen hr) (by linarith only [hs])
    _ _ ?_ ?_ ?_
  · push_cast
    exact le_rfl
  · push_cast
    exact le_rfl
  · linarith only [hb]

end
end Q474.Geometry

