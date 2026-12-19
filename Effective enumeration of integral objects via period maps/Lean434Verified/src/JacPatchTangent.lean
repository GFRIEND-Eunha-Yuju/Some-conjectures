import JacDual

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open scoped DualNumber

namespace Bridge434.Jac

theorem exists_patch_tangent {X : Scheme.{0}} {K F : Type}
    [Field K] [Field F] [Algebra K F] {π : X ⟶ Sp K} (P : Patch π)
    (y : X.pt F) (hy : y.support ∈ P.U)
    (hbase : π.pt y = Sp.pt (algebraMap K F)) (w : Fin P.n → F)
    (hw : P.ideal ≤ RingHom.ker (MvPolynomial.aeval (dualPoint (P.ev y) w))) :
    ∃ v : π.Tangent y, ∀ i, v.raw (P.z i) = w i := by
  obtain ⟨d, hd, hu, he⟩ := (P.ideal_le_ker_iff _).mp hw
  have hb : π.pt d = (π.pt y).map (algebraMap F F[ε]) := by
    rw [hd, hbase, Sp.pt_map]
    apply congrArg Sp.pt
    exact RingHom.ext fun _ => rfl
  have hr : d.map (DualNumber.red F) = y := by
    refine P.pt_ext (by rwa [Scheme.pt.support_map]) hy ?_ ?_
    · change (π.pt d).map (DualNumber.red F) = π.pt y
      rw [hb, Scheme.pt.map_map]
      have hi : (DualNumber.red F).comp (algebraMap F F[ε]) = RingHom.id F := by
        exact RingHom.ext fun _ => rfl
      rw [hi, Scheme.pt.map_id]
    · rw [P.coord_map hu, Patch.coord, Patch.coord, List.map_ofFn, he] <;> rfl
  obtain ⟨v, hv⟩ := Scheme.Hom.Tangent.exists_dualPt d hr hb
  refine ⟨v, fun i => ?_⟩
  have hi : d.eval (P.z i) = dualPoint (P.ev y) w i := congrFun he i
  rw [← hv, v.eval_dualPt] at hi
  exact congrArg TrivSqZeroExt.snd hi

end Bridge434.Jac
