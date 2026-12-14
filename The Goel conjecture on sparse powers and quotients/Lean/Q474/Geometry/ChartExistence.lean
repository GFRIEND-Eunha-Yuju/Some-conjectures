import Q474.Geometry.GenericVolumeFrame
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

variable {K : Type} [Field K] {Y : SchFT K} {n : ℕ}

theorem exists_affine_chart (h : SmoothN Y.π n) (x : Y.X) :
    ∃ (V : Y.X.affineOpens) (z : Fin n → Γ(Y.X,V.val)),
      x ∈ V.val ∧ (V.val : Set Y.X).Nonempty ∧ ChartOn Y.π V.val z := by
  obtain ⟨_,hz⟩ := h.exists_chart x
  obtain ⟨V,hx,e,t,_,hV,_,ht⟩ := hz.exists_affine (isAffineOpen_top (Sp K))
    (show Y.π x ∈ (⊤ : (Sp K).Opens) from trivial)
    (show x ∈ (⊤ : Y.X.Opens) from trivial)
  exact ⟨⟨V,hV⟩,t,hx,⟨x,hx⟩,
    (Y.π.forall_chart_iff_affine (isAffineOpen_top (Sp K)) hV e t).mpr ht⟩

theorem smoothN_of_chartOn [IsIntegral Y.X] [Smooth Y.π] {U : Y.X.Opens}
    (hU : (U : Set Y.X).Nonempty) (w : Fin n → Γ(Y.X,U)) (hw : ChartOn Y.π U w) :
    SmoothN Y.π n := by
  obtain ⟨x,hx⟩ := hU
  have hd : Y.π.rdim x = n := by rw [(hw x hx).rdim,Nat.card_fin]
  obtain ⟨_,hm⟩ := constRdim Y.π
  exact ⟨inferInstance,fun y => (hm y).trans ((hm x).symm.trans hd)⟩

end Q474.Geometry
