import JacPatch
import JacFrame
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Bridge434.Jac

theorem exists_patch_chart {X : Scheme.{0}} {K k : Type}
    [Field K] [Field k] {π : X ⟶ Sp K} (P : Patch π)
    {x : X.pt k} (hx : x.support ∈ P.U) (h : π.SmoothAt x.support) :
    ∃ b : Fin (π.rdim x.support) → Fin P.n,
      π.Chart x.support (fun j => P.z (b j) x.support) := by
  classical
  obtain ⟨z, hz⟩ := h.exists_chart
  let e := LinearEquiv.ofBijective (π.tangentEval x z)
    (Scheme.Hom.Chart.bijective_tangentEval hz)
  let T := π.tangentEval x (fun i => P.z i x.support)
  have ht : Function.Injective T := patch_tangent_injective P hx
  let D := LinearMap.toMatrix' (T.comp e.symm.toLinearMap)
  have hd (w : Fin (π.rdim x.support) → k) : D.mulVec w = T (e.symm w) := by
    simp [D]
  have hi : Function.Injective D.mulVec := by
    intro u v huv
    rw [hd, hd] at huv
    exact e.symm.injective (ht huv)
  obtain ⟨b, _, hb⟩ := exists_frame_projection D hi
  refine ⟨b, (Scheme.Hom.chart_iff_bijective_tangentEval x h _).mpr ?_⟩
  have hc := hb.comp e.bijective
  change Function.Bijective (fun v : π.Tangent x => fun j => T v (b j))
  simpa only [Function.comp_def, hd, LinearEquiv.symm_apply_apply] using hc

end Bridge434.Jac
