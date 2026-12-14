import Q473.CountBridge.SchemeHeightLocal
import Q473.HeightBridge.SubspaceGrowth
import Q473.HeightBridge.SectionBudget

/-! The height comparison only uses the finite subspaces supplied by general type. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    [Algebra k X.functionField] [CharZero X.functionField]
    {n : ℕ} {A D : Type} [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]

theorem LineAtlasSubspaceGrowth (z : X ⟶ ptSpec k)
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    {c : ℝ} (growth : CanonicalGrowthData z n b c)
    (L : LineAtlas k X.functionField A) (U : A → Set X)
    (hchart : ∀ a f, (∀ x ∈ U a, f ∈ ChartRings.stalkRing X x) → f ∈ L.chart a)
    (hframe : StalkFrame (X := X) b L U) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ V : Submodule k X.functionField,
      FiniteDimensional k ↥V ∧ c * (m : ℝ) ^ (n+1) ≤ Module.finrank k ↥V ∧ V ≤ L.V m := by
  intro N
  obtain ⟨m, hm, V, hV, hdim, hlocal⟩ := growth N
  have hle : V ≤ L.V m := by
    intro f hf a
    apply hchart a (f / L.J a ^ m)
    intro x hx
    obtain ⟨r, g, h⟩ := hlocal f hf x
    obtain ⟨hQ, B, hB⟩ := hframe a x hx
    rw [h]
    exact regular_stalk_coefficient b B (L.J_ne a) hB r g m
  exact ⟨m, hm, V, hV, hdim, hle⟩

/-- Build the height charts from actual local differentials and regular
coordinate ratios. The chart rings are intersections of stalks. -/
theorem not_dense_of_local_bases [Nontrivial X] (z : X ⟶ ptSpec k) [LocallyOfFiniteType z] [IsSeparated z]
    (external : FixedRelativeJacobianAt k)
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
    {c : ℝ} (hc : 0 < c) (growth : CanonicalGrowthData z n b c)
    (generate : ∀ L : LineAtlas k X.functionField A,
      (∀ a z, z ∈ L.chart a ↔ ∀ x ∈ opens a, z ∈ ChartRings.stalkRing X x) →
      (∀ a a' z, z ∈ L.overlap a a' ↔
        ∀ x ∈ opens a ⊓ opens a', z ∈ ChartRings.stalkRing X x) →
      L.H = (fun a => algebraMap Γ(X,U) X.functionField (g (j a))) →
      ∀ σ : ↥L.Hyper, L.PointwiseGeneration σ)
    (hilbert : HyperplaneHilbertInput (k := k) X n opens
      (fun a => algebraMap Γ(X,U) X.functionField (g (j a)))) :
    ¬ Dense (sectionPoints z) := by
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
  letI := ChartDomain.chartAlgebra z U
  letI := ChartDomain.fractionRing X U affine
  letI : IsScalarTower k Γ(X,U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap k X.functionField =
      (SchemePoints.sectionScalar z U ≫ X.germToFunctionField U).hom
    rw [scalar, ChartDomain.sectionScalar_germ, ChartDomain.sectionScalar_germ]
  let q : MvPolynomial D k →ₐ[k] Γ(X,U) := MvPolynomial.aeval g
  have hq (j : D) : q (MvPolynomial.X j) = g j := MvPolynomial.aeval_X g j
  obtain ⟨normalized, hval⟩ := projectiveCoords_chart_eval ι i₀
    (fun p => SchemePoints.point (sectionFamily z) p ∈ U)
    (fun p hp j => SchemePoints.spec (sectionFamily z) U p hp (g j))
    (fun p hp => by rw [h₀, map_one]) hchart
  obtain ⟨m, hm, t, ht⟩ := L.twisted_of_subspace_growth σ hneσ n twist hc
    (LineAtlasSubspaceGrowth z b growth L sets sections stalk)
  rw [sectionPoints_eq_range]
  refine not_dense_of_standard_projective_twist z (sectionFamily z) (fun p => p.property)
    U (ChartDomain.hscalar z U) q hgen external (fun p => projectiveCoords i₀ (ι p))
    f L (b.map (absoluteDifferentials k X.functionField)) det
    (fun p => projectiveCoords_ne_zero _ _) (projectiveCoords_injective ι hinj i₀)
    i₀ normalized ?_ frame hd ?_ m hm t ht equations Q d hQ ?_
    (coordinate_radical_of_projective_cover equations Q hI (fun a => ⟨d a, hQ a⟩) hcover)
    (fun a w => present a w.val ((eqv a w.val).mp w.property)) units
  · intro p hp j
    rw [hq]
    exact hval p hp j
  · intro j
    rw [hq]
    exact hyper j
  · intro p r w hw
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _
      (projectiveCoords_ne_zero i₀ (ι p)) (ι p).rep_ne_zero).mp
        ((mk_projectiveCoords i₀ (ι p)).trans (ι p).mk_rep.symm)
    rw [← ha, smul_smul]
    exact hvanish p _ w hw

end Q473.CountBridge
