import Q473.HeightBridge.RegularGerms
import Q473.HeightBridge.Growth
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Noetherianity of chart rings and their Cartier quotients -/

open AlgebraicGeometry CategoryTheory

namespace Q473.Height.ChartRings

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k A : Type} [Field k] (X : Scheme.{0}) [IsIntegral X]
    [Algebra k X.functionField]

/-- On a nonempty affine open the intersection of the stalk rings is
the image of the affine coordinate ring inside the function field. -/
theorem noetherian_of_affine [IsLocallyNoetherian X]
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (R : Subalgebra k X.functionField)
    (eqv : ∀ w, w ∈ R ↔ ∀ x ∈ U, w ∈ stalkRing X x) :
    IsNoetherianRing ↥R := by
  let _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let φ : Γ(X, U) →+* ↥R :=
    (algebraMap Γ(X, U) X.functionField).codRestrict R
      (fun s => (eqv _).mpr (germ_mem X s))
  have surj : Function.Surjective φ := by
    intro w
    obtain ⟨s, hs⟩ := mem_range_of_forall_stalk X U w.val ((eqv _).mp w.property)
    exact ⟨s, Subtype.ext hs⟩
  exact isNoetherianRing_of_surjective _ _ φ surj

theorem noetherian_of_locallyOfFiniteType
    (z : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType z]
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (R : Subalgebra k X.functionField)
    (eqv : ∀ w, w ∈ R ↔ ∀ x ∈ U, w ∈ stalkRing X x) :
    IsNoetherianRing ↥R := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian z
  exact noetherian_of_affine X U hU R eqv

theorem hyperplane_noetherian [IsLocallyNoetherian X]
    (L : LineAtlas k X.functionField A) (σ : ↥L.Hyper) (U : A → X.Opens)
    (hne : ∀ a, (U a : Set X).Nonempty) (affine : ∀ a, IsAffineOpen (U a))
    (eqv : ∀ a w, w ∈ L.chart a ↔ ∀ x ∈ U a, w ∈ stalkRing X x) :
    ∀ a, IsNoetherianRing (L.hyperplaneRing σ a) := by
  intro a
  let _ : Nonempty (U a) := ⟨⟨(hne a).choose, (hne a).choose_spec⟩⟩
  let _ : IsNoetherianRing ↥(L.chart a) :=
    noetherian_of_affine X (U a) (affine a) (L.chart a) (eqv a)
  unfold LineAtlas.hyperplaneRing
  infer_instance

end Q473.Height.ChartRings
