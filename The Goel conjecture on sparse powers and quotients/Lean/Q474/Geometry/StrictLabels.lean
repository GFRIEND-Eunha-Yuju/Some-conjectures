import Q474.Geometry.EffectiveGeometry
import Q474.Presentation
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

variable {K : Type} [Field K]

def strictLabels (Y : SchFT K) (J : Y.X.IdealSheafData) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Y.X.IdealSheafData), Y.π.SNC I ∧ J = ∏ i, I i

theorem strictLabels_iff (Y : SchFT K) (J : Y.X.IdealSheafData) :
    strictLabels Y J ↔ SNC Y.π J.support ∧ J = boundaryIdeal J.support := by
  classical
  constructor
  · rintro ⟨n,I,hs,rfl⟩
    have hd : ∀ x, x ∈ (∏ i, I i).support ↔ ∃ i, x ∈ (I i).support := by
      intro x
      rw [mem_support_prod]
      simp
    exact ⟨⟨Fin n,I,hs,hd⟩,(boundaryIdeal_eq_prod hs hd).symm⟩
  · rintro ⟨⟨ι,I,hs,hd⟩,he⟩
    have := hs.finite
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have hr := hs.restrict (e := e.symm) e.symm.injective
    refine ⟨n,fun i => I (e.symm i),hr,he.trans (boundaryIdeal_eq_prod hr ?_)⟩
    intro x
    rw [hd]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,by simpa using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨e.symm i,hi⟩

theorem semi_strictLabels :
    Can (EFIELD k, ESCH k Y, INPUT J : Y.X.IdealSheafData, semi (strictLabels Y J)) := by
  eff_intro' k Y J
  unfold strictLabels
  eff

end
end Q474.Geometry
