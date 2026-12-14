import Q474.Geometry.PolynomialHeight
import Q474.GeneratedPair
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    [IsIntegral X] [IsProjective π]
attribute [local instance] IsProjective.isProper

theorem big_via_pair (e : ProjectiveEmbedding π) (L N R M : X.Line)
    (iso : R.Isomorphic (L*M)) (d : ℕ) :
    Big (L^d / N) ↔ ∃ k : ℕ, 0 < k ∧
      Eff (((R / M)^d / N)^k / e.j.lineMap (PSpace.O1 e.ι)) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have ht : (e.j.lineMap (PSpace.O1 e.ι)).IsVeryAmple π := by
    have := e.closed
    exact ⟨e.ι,Finite.of_equiv _ e.index,e.j,inferInstance,.refl _⟩
  have h : (R / M).Isomorphic L := by
    have h' := iso.mul (.refl M⁻¹)
    rwa [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_cancel_right] at h'
  have hh := (h.pow d).mul (.refl N⁻¹)
  rw [← div_eq_mul_inv,← div_eq_mul_inv] at hh
  exact hh.big_iff.symm.trans (big_iff_exists_eff_div ht.isRelAmple.isAmple.big)

end Q474.Geometry
