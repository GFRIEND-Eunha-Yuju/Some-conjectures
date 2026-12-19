import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Smooth opens over a perfect field

Topological density of the smooth locus detects reducedness at the generic
points. Scheme-theoretic density detects reducedness everywhere. For `SchFT`
the structure map is locally of finite presentation automatically.
-/

open CategoryTheory TopologicalSpace
noncomputable section
universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- Universal property of the smooth locus for restrictions on the source. -/
theorem le_smoothLocus_iff (f : X ⟶ Y) [LocallyOfFinitePresentation f] (U : X.Opens) :
    U ≤ f.smoothLocus ↔ Smooth (U.ι ≫ f) := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, ← top_le_iff]
  exact ⟨fun h x _ ↦ h x.property, fun h x hx ↦ @h ⟨x, hx⟩ trivial⟩

theorem smoothLocus_smooth (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) :=
  (f.le_smoothLocus_iff _).mp le_rfl

variable {k : Type u} [Field k] [PerfectField k] (π : X ⟶ Sp k)
  [LocallyOfFinitePresentation π]

/-- A dense smooth locus is equivalent to reducedness at all generic points,
even if there are nilpotents supported away from those points. -/
theorem isDominant_smoothLocus_iff :
    IsDominant π.smoothLocus.ι ↔ ∀ x : X, IsMax x → _root_.IsReduced (X.Os x) := by
  rw [isDominant_iff, DenseRange, π.smoothLocus.range_ι]
  constructor
  · intro hd x hx
    have := LocallyOfFiniteType.isLocallyNoetherian π
    obtain ⟨y, hy, hxy⟩ := (Scheme.mem_closure_open_iff π.smoothLocus.isOpen).mp (hd x)
    have hm : x ∈ π.smoothLocus := (show x ⤳ y from hx hxy).mem_open π.smoothLocus.isOpen hy
    exact (π.smoothAt_iff_isReduced_of_isMax hx).mp ⟨π.fpAt x, mem_smoothLocus.mp hm⟩
  · intro h
    apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := X))).mono
    intro x hx
    have hm := Scheme.isMax_iff_generic.mpr hx
    exact mem_smoothLocus.mpr ((π.smoothAt_iff_isReduced_of_isMax hm).mpr (h x hm)).formal

/-- Scheme-theoretic density rules out nilpotents even away from generic points. -/
theorem isSchemeTheoreticallyDominant_smoothLocus_iff :
    IsSchemeTheoreticallyDominant π.smoothLocus.ι ↔ IsReduced X := by
  constructor
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have := π.smoothLocus_smooth
    have := Smooth.isReduced (π.smoothLocus.ι ≫ π)
    exact IsSchemeTheoreticallyDominant.isReduced π.smoothLocus.ι
  · intro h
    have := Opens.isDominant_ι π.dense_smoothLocus_of_perfectField
    exact IsSchemeTheoreticallyDominant.of_isDominant π.smoothLocus.ι

end Scheme.Hom

namespace SFT

variable {k : Type u} [Field k] (X : SchFT k)

local instance : LocallyOfFinitePresentation X.π :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- The smooth locus of a finite type scheme, with finite presentation inferred. -/
abbrev smoothLocus : X.X.Opens := X.π.smoothLocus

theorem smoothLocus_smooth : Smooth (X.smoothLocus.ι ≫ X.π) :=
  X.π.smoothLocus_smooth

variable [PerfectField k]

theorem genericPoint_mem_smoothLocus [IsIntegral X.X] :
    genericPoint X.X ∈ X.smoothLocus :=
  X.π.genericPoint_mem_smoothLocus_of_perfectField

theorem isDominant_smoothLocus [IsReduced X.X] : IsDominant X.smoothLocus.ι :=
  Opens.isDominant_ι X.π.dense_smoothLocus_of_perfectField

/-- Intersecting with the smooth locus preserves density, including on a
reducible source. This retains any open condition already imposed on `B`. -/
theorem exists_dense_smooth_open_le [IsReduced X.X] (B : X.X.Opens) [IsDominant B.ι] :
    ∃ V : X.X.Opens, V ≤ B ∧ IsDominant V.ι ∧ Smooth (V.ι ≫ X.π) := by
  have hd : Dense (B : Set X.X) := by simpa only [DenseRange, B.range_ι] using B.ι.denseRange
  refine ⟨X.smoothLocus ⊓ B, inf_le_right, ?_, (X.π.le_smoothLocus_iff _).mp inf_le_left⟩
  exact Opens.isDominant_ι (X.π.dense_smoothLocus_of_perfectField.inter_of_isOpen_right hd B.isOpen)

/-- A smooth affine patch can be chosen inside any prescribed nonempty open. -/
theorem exists_affine_smooth_open_le [IsReduced X.X] (B : X.X.Opens)
    (hB : (B : Set X.X).Nonempty) :
    ∃ V : X.X.Opens, V ≤ B ∧ (V : Set X.X).Nonempty ∧ IsAffineOpen V ∧ Smooth (V.ι ≫ X.π) := by
  obtain ⟨x, hx, hs⟩ := X.π.dense_smoothLocus_of_perfectField.inter_open_nonempty _ B.isOpen hB
  obtain ⟨V, ha, hv, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ B ⊓ X.smoothLocus from ⟨hx, hs⟩)
  exact ⟨V, hle.trans inf_le_left, ⟨x, hv⟩, ha, (X.π.le_smoothLocus_iff V).mp
    (hle.trans inf_le_right)⟩

/-- The nonemptiness hypothesis is automatic for an integral scheme. -/
theorem exists_nonempty_smooth_open [IsReduced X.X] [Nonempty X.X] :
    ∃ V : X.X.Opens, (V : Set X.X).Nonempty ∧ Smooth (V.ι ≫ X.π) :=
  ⟨X.smoothLocus, X.π.dense_smoothLocus_of_perfectField.nonempty, X.smoothLocus_smooth⟩

end SFT
end AlgebraicGeometry
