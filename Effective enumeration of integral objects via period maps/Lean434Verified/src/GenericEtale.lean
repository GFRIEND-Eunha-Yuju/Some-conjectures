import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import Mathlib.RingTheory.Etale.Field

/-! # Generic étaleness in characteristic zero

At generic points of reduced schemes the local rings are fields. A quasi-finite
map between these fields is finite, hence separable in characteristic zero.
The target need not be smooth.
-/

open CategoryTheory TopologicalSpace
noncomputable section
universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Z : Scheme.{u}} (f : X ⟶ Z)

/-- The largest open on the source where the morphism is étale. -/
def etaleLocus : X.Opens :=
  ⟨{x | f.EtaleAt x}, isOpen_iff_mem_nhds.mpr fun _ ↦ EtaleAt.eventually⟩

@[simp] theorem mem_etaleLocus {x : X} : x ∈ f.etaleLocus ↔ f.EtaleAt x := Iff.rfl

theorem le_etaleLocus_iff (U : X.Opens) : U ≤ f.etaleLocus ↔ Etale (U.ι ≫ f) := by
  rw [etale_iff_forall_etaleAt]
  exact ⟨fun h x ↦ (U.ι.etaleAt x).comp (h x.property),
    fun h x hx ↦ (h ⟨x, hx⟩).of_open⟩

theorem etaleLocus_etale : Etale (f.etaleLocus.ι ≫ f) :=
  (f.le_etaleLocus_iff _).mp le_rfl

private theorem formallyEtale_of_quasiFinite_fields {K L : Type u} [Field K] [Field L]
    [CharZero K] (φ : K →+* L) (hq : φ.QuasiFinite) : φ.FormallyEtale := by
  let := φ.toAlgebra
  have : Algebra.QuasiFinite K L := hq
  have : Module.Finite K L := Module.Finite.of_quasiFinite
  exact Algebra.FormallyEtale.of_isSeparable K L

variable {k : Type u} [Field k] [CharZero k]

/-- Only the two stalks need to be reduced and quasi-finiteness is local at `x`. -/
theorem etaleAt_of_quasiFiniteAt_isMax (π : Z ⟶ Sp k) {x : X}
    [_root_.IsReduced (X.Os x)] [_root_.IsReduced (Z.Os (f x))]
    (hfp : f.FPAt x) (hq : f.QuasiFiniteAt x) (hx : IsMax x) (hz : IsMax (f x)) :
    f.EtaleAt x := by
  let := (Scheme.isField_os_of_isMax hx).toField
  let := (Scheme.isField_os_of_isMax hz).toField
  have := π.charZero_residueField (f x)
  have := (Z.res (f x)).charZero
  exact ⟨hfp, formallyEtale_of_quasiFinite_fields (f.mapOs x) hq⟩

/-- Every generic point of the source maps to a generic point of the target
when each irreducible component has dense image. -/
theorem isMax_of_dominant_components
    (hd : ∀ C ∈ irreducibleComponents X, Dense (f '' C)) (x : X) (hx : IsMax x) :
    IsMax (f x) := by
  have h := (IsGenericPoint.image (show IsGenericPoint x (closure {x}) from rfl)
    f.continuous)
  rw [(hd _ (Scheme.isMax_iff_generic.mp hx)).closure_eq] at h
  exact fun y _ ↦ h.specializes (Set.mem_univ y)

end Scheme.Hom

namespace SFT.Hom

variable {k : Type u} [Field k] [CharZero k] {X Z : SchFT k}
  [IsReduced X.X] (c : X ⟶ Z) [LocallyQuasiFinite c.hom]

section Reduced
variable [IsReduced Z.X]

/-- All points over generic points of the target are étale. -/
theorem etaleAt_of_isMax_image {x : X.X} (hz : IsMax (c.hom x)) : c.hom.EtaleAt x := by
  have : LocallyOfFinitePresentation c.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact c.hom.etaleAt_of_quasiFiniteAt_isMax Z.π (c.hom.fpAt x)
    (c.hom.quasiFiniteAt x) (c.hom.strictMono_of_locallyQuasiFinite.isMax_of_apply hz) hz

theorem isDominant_etaleLocus_of_isMax (hg : ∀ x, IsMax x → IsMax (c.hom x)) :
    IsDominant c.hom.etaleLocus.ι := by
  constructor
  unfold DenseRange
  rw [c.hom.etaleLocus.range_ι]
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := X.X))).mono
  intro x hx
  have hm := Scheme.isMax_iff_generic.mpr hx
  exact c.etaleAt_of_isMax_image (hg x hm)

/-- Generic étaleness for a locally quasi-finite map with dominant components. -/
theorem isDominant_etaleLocus
    (hd : ∀ C ∈ irreducibleComponents X.X, Dense (c.hom '' C)) :
    IsDominant c.hom.etaleLocus.ι :=
  c.isDominant_etaleLocus_of_isMax (c.hom.isMax_of_dominant_components hd)

end Reduced

open OAI.NumberTheory.Transcendence.Spectral

variable [IsIntegral Z.X] [IsDominant c.hom]

/-- A dominant quasi-compact morphism reaches the generic point. For a
locally quasi-finite morphism every point of this fibre is étale. -/
theorem genericPoint_mem_range_etaleLocus :
    genericPoint Z.X ∈ Set.range (c.hom.etaleLocus.ι ≫ c.hom) := by
  have : SpectralSpace X.X := {}
  have : SpectralSpace Z.X := {}
  obtain ⟨_, ⟨x, rfl⟩, hs⟩ := (isPatchClosed_range c.hom.isSpectralMap).mem_closure_iff.mp
    (c.hom.denseRange (genericPoint Z.X))
  have hx : IsMax (c.hom x) := fun y _ ↦ hs.trans (genericPoint_specializes y)
  exact ⟨⟨x, c.etaleAt_of_isMax_image hx⟩, (hs.antisymm (genericPoint_specializes _)).eq⟩

/-- Whole-map dominance suffices for a single nonempty étale open, even
when some components of the source do not dominate the target. -/
theorem exists_nonempty_etale_open :
    ∃ V : X.X.Opens, (V : Set X.X).Nonempty ∧ Etale (V.ι ≫ c.hom) := by
  obtain ⟨x, _⟩ := c.genericPoint_mem_range_etaleLocus
  exact ⟨c.hom.etaleLocus, ⟨x.val, x.property⟩, c.hom.etaleLocus_etale⟩

end SFT.Hom
end AlgebraicGeometry
