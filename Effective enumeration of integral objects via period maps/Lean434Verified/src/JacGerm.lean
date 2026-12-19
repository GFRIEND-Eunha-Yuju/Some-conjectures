import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
import JacVolume
import Mathlib.Algebra.MvPolynomial.Rename

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial

namespace Bridge434.Jac

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
  {σ : Type*} (P : Patch π) (x : X)

theorem patch_aeval_germ (p : MvPolynomial (Fin P.n) k) :
    letI := (π.spOs x).toAlgebra
    aeval (fun j => P.z j x) p = P.eval p x := by
  letI := (π.spOs x).toAlgebra
  change aeval (fun j => P.z j x) p = (eval₂ π.spCoord P.z p) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C]
    change π.spOs x a = π.spCoord a x
    rw [π.spOs_apply]
  | add p q hp hq =>
    rw [map_add, eval₂_add, hp, hq]
    rfl
  | mul_X p i hp =>
    rw [map_mul, aeval_X, eval₂_mul, eval₂_X, hp]
    rfl

theorem patch_aeval_zero (hx : x ∈ P.U) {p : MvPolynomial (Fin P.n) k}
    (hp : p ∈ P.ideal) :
    letI := (π.spOs x).toAlgebra
    aeval (fun j => P.z j x) p = 0 := by
  letI := (π.spOs x).toAlgebra
  have h : P.substitution p = 0 := hp
  rw [patch_aeval_germ P x p, ← P.corr_substitution p x hx, h, map_zero]

theorem patch_aeval_rename_zero (hx : x ∈ P.U) (ρ : σ ≃ Fin P.n)
    {p : MvPolynomial (Fin P.n) k} (hp : p ∈ P.ideal) :
    letI := (π.spOs x).toAlgebra
    aeval (fun j => P.z (ρ j) x) (rename ρ.symm p) = 0 := by
  letI := (π.spOs x).toAlgebra
  rw [aeval_rename, Function.comp_def]
  simp only [Equiv.apply_symm_apply]
  exact patch_aeval_zero P x hx hp

theorem patch_aeval_of_rename_mem (hx : x ∈ P.U) (ρ : σ ≃ Fin P.n)
    {q : MvPolynomial σ k} (hq : rename ρ q ∈ P.ideal) :
    letI := (π.spOs x).toAlgebra
    aeval (fun j => P.z (ρ j) x) q = 0 := by
  letI := (π.spOs x).toAlgebra
  have h := patch_aeval_zero P x hx hq
  rw [aeval_rename] at h
  exact h

end Bridge434.Jac
