import Q473.CountBridge.SchemeHeightStandard
import Q473.CountBridge.SchemeHeightFrames
import Q473.CountBridge.SchemeHeightFiniteness
import Q473.HeightBridge.HyperplaneFrames
import Q473.HeightBridge.HyperplaneAvoidance
import Q473.HeightBridge.ChartNoetherian
import Q473.HeightBridge.HyperplanePowers

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    [Algebra k X.functionField] [CharZero X.functionField]
    {n : ℕ} {A D : Type} [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]

/-- The Hilbert polynomial bounds the compatible tuples on these charts. -/
def HyperplaneHilbertInput (X : Scheme.{0}) [IsIntegral X] [Algebra k X.functionField]
    (n : ℕ) (opens : A → X.Opens)
    (H : A → X.functionField) : Prop :=
  ∀ L : LineAtlas k X.functionField A,
    (∀ a z, z ∈ L.chart a ↔ ∀ x ∈ opens a, z ∈ ChartRings.stalkRing X x) →
    (∀ a a' z, z ∈ L.overlap a a' ↔
      ∀ x ∈ opens a ⊓ opens a', z ∈ ChartRings.stalkRing X x) →
    L.H = H →
    ∀ σ : ↥L.Hyper, σ.val = 1 →
      (∀ d, FiniteDimensional k ↥(L.hyperplaneSections σ d)) ∧
      ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
        (Module.finrank k ↥(L.hyperplaneSections σ d) : ℝ) ≤ P.eval (d : ℝ)

/-- Build the height charts from actual local differentials and regular
coordinate ratios. The chart rings are intersections of stalks. -/
theorem chartData_of_local_bases (z : X ⟶ ptSpec k) [LocallyOfFiniteType z]
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    (scalar : algebraMap k X.functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom)
    (U : X.Opens) [Nonempty U] (affine : IsAffineOpen U)
    (g : D → Γ(X,U))
    (hgen : letI := ChartDomain.chartAlgebra z U
            Function.Surjective (MvPolynomial.aeval (R := k) g))
    (ι : AllSections z → Projectivization k (D → k)) (hinj : Function.Injective ι)
    (i₀ : D) (h₀ : g i₀ = 1)
    (hchart : ∀ p hp, ∃ h : (fun j => SchemePoints.spec (sectionFamily z) U p hp (g j)) ≠ 0,
      Projectivization.mk k _ h = ι p)
    (equations : Ideal (MvPolynomial D k))
    (hI : equations.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (Q : A → MvPolynomial D k) (d : A → ℕ)
    (hQ : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) w, w ∈ equations →
      MvPolynomial.eval (c • (ι p).rep) w = 0)
    (hcover : ∀ p : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule D k),
      equations ≤ p.asHomogeneousIdeal.toIdeal →
      ∃ a, p ∈ ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule D k) (Q a))
    (opens : A → X.Opens) (haff : ∀ a, IsAffineOpen (opens a))
    (hne : ∀ a, (opens a : Set X).Nonempty)
    (cover : ∀ x : X, ∃ a, x ∈ opens a)
    (f : A → Fin (n+1) → X.functionField)
    (localBasis : ∀ a, ∀ x ∈ opens a, StalkDlogAt X x (f a))
    (j : A → D)
    (hcoord : ∀ a, algebraMap Γ(X,U) X.functionField (g (j a)) ≠ 0)
    (regular : ∀ a i y, y ∈ opens a →
      algebraMap Γ(X,U) X.functionField (g i) /
      algebraMap Γ(X,U) X.functionField (g (j a)) ∈ ChartRings.stalkRing X y)
    (present : ∀ a w, (∀ y ∈ opens a, w ∈ ChartRings.stalkRing X y) →
      StandardFraction (fun p => projectiveCoords i₀ (ι p))
        (SchemePoints.R (sectionFamily z)) (SchemePoints.φ (sectionFamily z)) (Q a) (d a) w)
    (finite : PluricanonicalFinite (X := X) b)
    (generate : ∀ L : LineAtlas k X.functionField A,
      (∀ a z, z ∈ L.chart a ↔ ∀ x ∈ opens a, z ∈ ChartRings.stalkRing X x) →
      (∀ a a' z, z ∈ L.overlap a a' ↔
        ∀ x ∈ opens a ⊓ opens a', z ∈ ChartRings.stalkRing X x) →
      L.H = (fun a => algebraMap Γ(X,U) X.functionField (g (j a))) →
      ∀ σ : ↥L.Hyper, L.PointwiseGeneration σ)
    (hilbert : HyperplaneHilbertInput (k := k) X n opens
      (fun a => algebraMap Γ(X,U) X.functionField (g (j a)))) :
    ProjectiveChartData z n b := by
  classical
  let y : D → X.functionField := fun i => algebraMap Γ(X,U) X.functionField (g i)
  let sets : A → Set X := fun a => (opens a : Set X)
  have constants (x : X) (r : k) : algebraMap k X.functionField r ∈ ChartRings.stalkRing X x := by
    rw [scalar]
    exact ChartRings.germ_mem X (W := ⊤) ((SchemePoints.sectionScalar z ⊤).hom r) x trivial
  have hu := HyperplaneFrames.H_unit k X constants opens y j regular
  obtain ⟨L, frame, hL, hOverlap, hH, det, sections, stalk, hd, units⟩ :=
    schemeHeightFrames (X := X) b sets hne constants (HyperplaneFrames.H y j)
      hcoord hu f localBasis
  have eqv (a : A) (w : X.functionField) :
      w ∈ L.chart a ↔ ∀ x ∈ opens a, w ∈ ChartRings.stalkRing X x := by
    rw [hL]
    rfl
  have hyper := HyperplaneFrames.coordinate_mem k X constants opens y j regular L hH hL
  have hy : y i₀ = 1 := by simp [y, h₀]
  obtain ⟨σ,hσ,hneσ,_⟩ := HyperplaneFrames.exists_sigma k X constants opens y j regular L
    hH hL i₀ hy
  letI : ∀ m, FiniteDimensional k ↥(L.V m) := LineAtlasFinite (X := X) b L sets
    (fun a w => (eqv a w).mp) cover f units det finite
  have overlap (a a' : A) (w : X.functionField) :
      w ∈ L.overlap a a' ↔ ∀ x ∈ opens a ⊓ opens a', w ∈ ChartRings.stalkRing X x := by
    rw [hOverlap]
    rfl
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian z
  have noeth := ChartRings.hyperplane_noetherian X L σ opens hne haff eqv
  have glob (a : A) : L.H a ∈ L.Hyper := by
    rw [hH]
    exact hyper (j a)
  obtain ⟨twist⟩ := L.hyperplaneTwist_of_generation σ n
    ⟨noeth, L.common_power σ noeth glob (generate L eqv overlap hH σ), hilbert L eqv overlap hH σ hσ⟩
  exact ProjectiveChartData.charts A D U affine g hgen ι hinj i₀ h₀ hchart f L det sets
    sections stalk frame hd hyper σ hneσ twist equations hI Q d hQ hvanish hcover
    (fun a w => present a w.val ((eqv a w.val).mp w.property)) units

end Q473.CountBridge
