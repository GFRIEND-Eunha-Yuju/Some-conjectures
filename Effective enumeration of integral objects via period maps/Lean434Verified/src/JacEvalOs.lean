import OAI.NumberTheory.EffectiveVojta.AffinePatch
import JacVolume

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open MvPolynomial

namespace Bridge434.Jac

variable {k F : Type} [Field k] [Field F] {X : Scheme.{0}} {π : X ⟶ Sp k}

theorem evalOs_patch_ev (P : Patch π) (y : X.pt F) :
    y.evalOs ∘ (fun j => P.z j y.support) = P.ev y := rfl

theorem evalOs_patch_coord (P : Patch π) (y : X.pt F) :
    List.ofFn (y.evalOs ∘ (fun j => P.z j y.support)) = P.coord y := rfl

theorem evalOs_aeval [Algebra k F] {σ : Type*} (y : X.pt F)
    (hy : π.pt y = Sp.pt (algebraMap k F)) (z : σ → X.Os y.support)
    (p : MvPolynomial σ k) :
    letI := (π.spOs y.support).toAlgebra
    y.evalOs (aeval z p) = aeval (y.evalOs ∘ z) p := by
  letI := (π.spOs y.support).toAlgebra
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    change y.eval (π.spCoord a) = algebraMap k F a
    rw [π.eval_spCoord, hy, Sp.toRingHom_pt]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

end Bridge434.Jac
