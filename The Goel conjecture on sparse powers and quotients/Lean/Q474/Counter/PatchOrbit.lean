import Q474.Counter.FamilyPatches
import Q474.Geometry.TorusPresentation
import Q474.TorusHeight

open Q474.Geometry AddMonoidAlgebra OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
namespace Q474.Counter

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    (e : K →+* L) (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ)

noncomputable def patchOrbit (i : Bool × Option α) : L :=
  e (torusEvaluation (orbitTuple g hg m)
    (torusPresentation K (Option α) (MvPolynomial.X i)))

theorem patchOrbit_eval (p : MvPolynomial (Bool × Option α) K) :
    p.eval₂ e (patchOrbit e g hg m) =
      e (torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) p)) := by
  have h : MvPolynomial.eval₂Hom e (patchOrbit e g hg m) =
      e.comp ((torusEvaluation (orbitTuple g hg m)).comp (torusPresentation K (Option α))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
        torusPresentation_C, torusEvaluation_single]
      simp
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h p

theorem patchOrbit_integral (hm : 0 < m) (v : FinPlace L)
    (ht : v.valuation L (m : L) = 1) (hu : ∀ j, v.abv (e (g j)) = 1)
    (i : Bool × Option α) : v.valuation L (patchOrbit e g hg m i) ≤ 1 := by
  have hp (j : Option α) : v.abv (patchOrbit e g hg m (true,j)) = 1 := by
    rw [patchOrbit, torusPresentation_pos, torusEvaluation_basis]
    cases j with
    | none =>
      simp [orbitTuple,hm]
      exact abv_eq_one_of_valuation v ht
    | some j =>
      change v.abv (e (g j ^ m)) = 1
      rw [map_pow,map_pow,hu,one_pow]
  apply (v.abv_le_one_iff _).mp
  obtain ⟨b,j⟩ := i
  cases b
  · have he : patchOrbit e g hg m (true,j) * patchOrbit e g hg m (false,j) = 1 := by
      rw [patchOrbit,patchOrbit,torusPresentation_pos,torusPresentation_neg,← map_mul,
        ← map_mul,single_mul_single,add_neg_cancel,one_mul,← one_def,map_one,map_one]
    have h := congrArg v.abv he
    rw [map_mul,hp,one_mul,map_one] at h
    exact h.le
  · exact (hp j).le

theorem patchOrbit_product {n : ℕ} (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) :
    (torusPolynomial (∏ i, p i)).eval₂ e (patchOrbit e g hg m) =
      ∏ i, e (torusEvaluation (orbitTuple g hg m) (p i)) := by
  rw [patchOrbit_eval,torusPresentation_polynomial,map_prod,map_prod]

theorem patchOrbit_expansion (hm : 0 < m) (p : AddMonoidAlgebra K (Option α → ℤ)) :
    e (torusEvaluation (orbitTuple g hg m) p) =
      ∑ u : ↥p.coeff.support, e (p.coeff u.val) *
        ((m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m) := by
  rw [torus_evaluation g hg m hm,map_sum]
  simp only [map_mul,map_pow,map_zpow₀,map_natCast]

end Q474.Counter
