import Q473.CountBridge.SchemeHeight
import Q473.CountBridge.SchemeHeightGrowth
import Q473.HeightBridge.ProjectiveCover
import Q473.HeightBridge.ProjectivePoints
import Q473.HeightBridge.ChartDomain
import Q473.HeightBridge.Growth
import Q473.HeightBridge.GradedSections

/-! # Projective geometry input for the height theorem -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] (z : X ⟶ ptSpec k)

abbrev AllSections (z : X ⟶ ptSpec k) :=
  {a : Spec (CommRingCat.of k) ⟶ X // a ≫ z = 𝟙 _}

/-- Chart data independent of the existence or dimensions of spaces of
pluricanonical forms. A standard affine open has polynomial coordinates.
Local top differentials are bases in the stalks, including at nonclosed points. -/
inductive ProjectiveChartData (z : X ⟶ ptSpec k) [Algebra k X.functionField] [CharZero X.functionField]
    (n : ℕ) (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k]) : Prop where
  | charts (A D : Type) [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]
    (U : X.Opens) [Nonempty U] (affine : IsAffineOpen U)
    (g : D → Γ(X, U))
    (hgen : letI := ChartDomain.chartAlgebra z U
            Function.Surjective (MvPolynomial.aeval (R := k) g))
    (ι : AllSections z → Projectivization k (D → k)) (hinj : Function.Injective ι)
    (i₀ : D) (h₀ : g i₀ = 1)
    (hchart : ∀ p hp, ∃ h : (fun j => SchemePoints.spec (sectionFamily z) U p hp (g j)) ≠ 0,
      Projectivization.mk k _ h = ι p)
    (f : A → Fin (n+1) → X.functionField) (L : LineAtlas k X.functionField A)
    (determinant : ∀ a, L.J a = (b.map (absoluteDifferentials k X.functionField)).det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a j)))
    (opens : A → Set X)
    (hsections : ∀ a y, (∀ x ∈ opens a, y ∈ ChartRings.stalkRing X x) → y ∈ L.chart a)
    (localBasis : StalkFrame (X := X) b L opens)
    (frame : A → Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄ℚ])
    (hd : ∀ a i, KaehlerDifferential.D ℚ X.functionField (f a i) = frame a i)
    (hyper : ∀ j, algebraMap Γ(X, U) X.functionField (g j) ∈ L.Hyper)
    (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (twist : L.HyperplaneTwist σ n)
    (equations : Ideal (MvPolynomial D k))
    (hI : equations.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (Q : A → MvPolynomial D k) (d : A → ℕ)
    (hQ : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) w, w ∈ equations →
      MvPolynomial.eval (c • (ι p).rep) w = 0)
    (hcover : ∀ p : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule D k),
      equations ≤ p.asHomogeneousIdeal.toIdeal →
      ∃ a, p ∈ ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule D k) (Q a))
    (present : ∀ a (w : L.chart a), StandardFraction
      (fun p => projectiveCoords i₀ (ι p))
      (SchemePoints.R (sectionFamily z)) (SchemePoints.φ (sectionFamily z))
      (Q a) (d a) w.val)
    (units : ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a) :
    ProjectiveChartData z n b

def StandardProjectiveData : Prop :=
  Nontrivial X ∧ ∀ [a : Algebra k X.functionField],
    algebraMap k X.functionField = (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom →
    letI : CharZero X.functionField := ChartDomain.fieldCharZero z
    ∀ n (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k]), ProjectiveChartData z n b

theorem chartData_to_height [Nontrivial X] [IsSeparated z]
    [Algebra k X.functionField] [CharZero X.functionField]
    (scalar : algebraMap k X.functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom)
    {n : ℕ} {b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k]}
    {c : ℝ} (hc : 0 < c) (growth : CanonicalGrowthData z n b c)
    (data : ProjectiveChartData z n b) : schemeHeightTarget _ X z := by
  classical
  cases data with
  | @charts A D _ _ _ _ U _ affine g hgen ι hinj i₀ h₀ hchart f L determinant
      opens hsections localBasis frame hd hyper σ hσ finite twist equations hI Q d
      hQ hvanish hcover present units =>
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
    obtain ⟨C, upper⟩ := L.hyperplane_of_twist σ n twist
    have lower := LineAtlasGrowth z b growth L opens hsections localBasis finite
    refine schemeHeightTarget.ofProjective k X z A (Fin (n+1)) D U
      (ChartDomain.hscalar z U) q hgen (fun p => projectiveCoords i₀ (ι p))
      f L (b.map (absoluteDifferentials k X.functionField)) determinant
      (fun p => projectiveCoords_ne_zero _ _) (projectiveCoords_injective ι hinj i₀)
      i₀ normalized ?_ frame hd ?_ σ hσ n c C hc lower upper equations Q d hQ ?_
      (coordinate_radical_of_projective_cover equations Q hI (fun a => ⟨d a, hQ a⟩) hcover)
      present units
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

theorem schemeHeight_of_generalType
    (g : SmoothGeneralType z) (pdata : StandardProjectiveData z) :
    schemeHeightTarget _ X z := by
  letI : Nontrivial X := pdata.1
  letI : IsProper z := g.proper
  letI : CharZero X.functionField := ChartDomain.fieldCharZero z
  obtain ⟨a, scalar, n, b, c, hc, growth⟩ := g.growth
  letI : Algebra k X.functionField := a
  exact chartData_to_height z scalar hc growth (pdata.2 scalar n b)

end Q473.CountBridge
