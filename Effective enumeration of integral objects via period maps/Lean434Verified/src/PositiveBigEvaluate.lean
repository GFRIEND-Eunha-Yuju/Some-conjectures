import PositiveBigRatios

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Positive

set_option backward.isDefEq.respectTransparency false

theorem big_evaluate {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Sp K) (x : X.pt K) (hx : π.pt x = Sp.pt (RingHom.id K))
    {ι : Type} (f : ι → X.Fn) (v : ι → K)
    (hl : ∀ i, ∃ y : X.Os x.support, X.toFn x.support y = f i ∧ x.evalOs y = v i)
    (P : MvPolynomial ι K)
    (hP : letI := π.spFn.toAlgebra; MvPolynomial.aeval f P = 0) :
    MvPolynomial.aeval v P = 0 := by
  letI := π.spFn.toAlgebra
  letI := (π.spOs x.support).toAlgebra
  let j : X.Os x.support →ₐ[K] X.Fn := ⟨X.toFn x.support, π.toFn_spOs x.support⟩
  let e : X.Os x.support →ₐ[K] K := ⟨x.evalOs, fun a => by
    change x.eval (π.spCoord a) = a
    rw [π.eval_spCoord, hx, Sp.toRingHom_pt]
    rfl⟩
  choose y hy hv using hl
  have hj : j.comp (MvPolynomial.aeval y) = MvPolynomial.aeval f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hy i
  have he : e.comp (MvPolynomial.aeval y) = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hv i
  have hzero : MvPolynomial.aeval y P = 0 := by
    have hinj : Function.Injective j := X.toFn_injective x.support
    apply hinj
    rw [map_zero, ← AlgHom.comp_apply, hj]
    exact hP
  rw [← he, AlgHom.comp_apply, hzero, map_zero]

end Positive
