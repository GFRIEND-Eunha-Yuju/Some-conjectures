import JacDual

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open scoped DualNumber
open MvPolynomial

namespace Bridge434.Jac

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {X : Scheme.{0}} {π : X ⟶ Sp k}

theorem patch_dual_ker (P : Patch π) (y : X.pt F)
    (hbase : π.pt y = Sp.pt (algebraMap k F)) (hy : y.support ∈ P.U)
    (v : π.Tangent y) :
    P.ideal ≤ RingHom.ker (aeval (dualPoint (P.ev y) (fun i => v.raw (P.z i)))) := by
  apply (P.ideal_le_ker_iff _).mpr
  refine ⟨v.dualPt, ?_, ?_, ?_⟩
  · rw [v.pt_dualPt, hbase]
    apply Sp.ptEquiv.injective
    change ((Sp.pt (algebraMap k F)).map (algebraMap F F[ε])).toRingHom =
      (Sp.pt (algebraMap k F[ε])).toRingHom
    rw [Sp.toRingHom_map, Sp.toRingHom_pt, Sp.toRingHom_pt] <;> rfl
  · rwa [v.support_dualPt]
  · funext i
    exact v.eval_dualPt (P.z i)

end Bridge434.Jac
