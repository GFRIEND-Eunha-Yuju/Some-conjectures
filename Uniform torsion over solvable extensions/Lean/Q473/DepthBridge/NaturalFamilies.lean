import Q473.DepthBridge.NaturalChange
import Q473.Main.Coleman

/-! The Coleman conclusions in terms of endomorphisms on all test schemes.
The same representatives work for every choice of pullback model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge
open Q473.Main
namespace Q473.DepthBridge

def NaturalGeometricColeman : Prop :=
  ∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
    ∀ i : FixedDimension n D, ∃ j ∈ s,
      ∀ (P : PullbackModel i.val.variety (geometricSpec i.val.K).hom)
        (Q : PullbackModel j.val.variety (geometricSpec j.val.K).hom),
        Nonempty (P.variety.NaturalEnd ≃+* Q.variety.NaturalEnd)

theorem naturalGeometricColeman_of_geometric
    (coleman : ∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) :
    NaturalGeometricColeman := by
  intro n D hn
  obtain ⟨s,hs,cover⟩ := coleman n D hn
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨j,hj,⟨e⟩⟩ := cover i
  exact ⟨j,hj,fun P Q =>
    ⟨((naturalGeometricRingEquiv P).trans e).trans (naturalGeometricRingEquiv Q).symm⟩⟩

theorem geometric_of_naturalGeometricColeman (coleman : NaturalGeometricColeman) :
    ∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety)) := by
  intro n D hn
  obtain ⟨s,hs,cover⟩ := coleman n D hn
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := cover i
  obtain ⟨P⟩ := exists_pullback_model i.val.variety (geometricSpec i.val.K).hom
  obtain ⟨Q⟩ := exists_pullback_model j.val.variety (geometricSpec j.val.K).hom
  obtain ⟨e⟩ := h P Q
  exact ⟨j,hj,⟨((naturalGeometricRingEquiv P).symm.trans e).trans
    (naturalGeometricRingEquiv Q)⟩⟩

end Q473.DepthBridge
