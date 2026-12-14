import Q474.Geometry.AffineDifferential
import Q474.Geometry.GenericVolumeFrame
import Q474.Geometry.DifferentialClear

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

theorem genericChart_span {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K}
    (h : SmoothN π n) (w : Fin n → X.Fn) (hw : π.Chart (genericPoint X) w) :
    letI := π.spFn.toAlgebra
    Submodule.span X.Fn (Set.range fun i => dlog K (w i)) = ⊤ := by
  let _ := π.spFn.toAlgebra
  obtain ⟨b,c,_,hb⟩ := h.genericVolume_det
  have hd : b.det (KaehlerDifferential.D K X.Fn ∘ w) ≠ 0 :=
    fun hz => genericVolume_ne_zero h w hw (by rw [hb,hz,mul_zero])
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).2
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : KaehlerDifferential.D K X.Fn (w i) = w i • dlog K (w i) := by
    rw [dlog,smul_smul,mul_inv_cancel₀ (genericChart_ne_zero h w hw i),one_smul]
  rw [Function.comp_apply,hi]
  exact Submodule.smul_mem _ (w i) (Submodule.subset_span ⟨i,rfl⟩)

set_option maxHeartbeats 1600000 in
theorem chart_clear {Y : SchFT K} [IsIntegral Y.X] (h : SmoothN Y.π n)
    (w : Fin n → Y.X.Fn) (hw : Y.π.Chart (genericPoint Y.X) w)
    (V : Y.X.affineOpens) [Nonempty V.val] (z : Fin n → Γ(Y.X,V.val)) :
    letI := Y.π.spFn.toAlgebra
    ∃ (d : Γ(Y.X,V.val)) (A : Fin n → Fin n → Γ(Y.X,V.val)), d ≠ 0 ∧
      ∀ j, affineGerm Y V d • KaehlerDifferential.D K Y.X.Fn (affineGerm Y V (z j)) =
        ∑ i, affineGerm Y V (A i j) • dlog K (w i) := by
  let _ := Y.π.spFn.toAlgebra
  let _ : Algebra Γ(Y.X,V.val) Y.X.Fn := (affineGerm Y V).toAlgebra
  have : IsFractionRing Γ(Y.X,V.val) Y.X.Fn :=
    functionField_isFractionRing_of_isAffineOpen Y.X V.val V.property
  exact differential_clear_span (K := K) (F := Y.X.Fn) Γ(Y.X,V.val)
    w (fun j => affineGerm Y V (z j)) (genericChart_span h w hw)

end
end Q474.Geometry
