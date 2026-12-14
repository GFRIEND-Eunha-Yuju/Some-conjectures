import Q473.CountBridge.PowerDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473.CountBridge

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {D : Scheme.{0}}

/-- A closed immersion into projective space over the stated base field.
The map on degree zero is required to be the constant-polynomial map. -/
def ClosedProjective (δ : D ⟶ ptSpec k) : Prop :=
  ∃ (n : ℕ) (i : D ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k))
    (c : k →+* ↥(MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 0)),
    IsClosedImmersion i ∧ (∀ x, (c x).val = MvPolynomial.C x) ∧
      i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) ≫
        Spec.map (CommRingCat.ofHom c) = δ

def ProjectiveCharts : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {X : Scheme.{0}} [IsIntegral X]
    (z : X ⟶ ptSpec L), Smooth z → 0 < topologicalKrullDim X →
    ClosedProjective z → StandardProjectiveData z

def WeakLang : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (X : Scheme.{0}) (z : X ⟶ ptSpec L),
    GeometricallyIrreducible z → ClosedProjective z → SmoothGeneralType z →
      ¬ Dense (sectionPoints z)

open Q473.Height in
theorem weakLang_of_jacobian
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (charts : ProjectiveCharts) : WeakLang := by
  intro L _ _ X z _ proj g
  let : IsIntegral X := g.integral
  exact langFor_schemeHeight external z
    (schemeHeight_of_generalType z g (charts z g.smooth g.positive proj))

/-- Geometric spreading has no input concerning heights or rational points. -/
structure ProjectiveSpread (δ : D ⟶ ptSpec k) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [alg : Algebra k R]
  [finiteType : Algebra.FiniteType k R]
  U : Scheme.{0}
  Z : Scheme.{0}
  z : Z ⟶ Spec (CommRingCat.of R)
  i : U ⟶ pullback δ (Spec.algebraMap k R)
  openImm : IsOpenImmersion i
  p : U ⟶ Z
  commutes : p ≫ z = i ≫ pullback.snd δ (Spec.algebraMap k R)
  V : Set Z
  openImage : IsOpen V
  image : V ⊆ Set.range p
  W : Set (Spec (CommRingCat.of R))
  openBase : IsOpen W
  nonempty : W.Nonempty
  meets : W ⊆ z '' V
  a : R
  ne : a ≠ 0
  fibers : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    (φ : R →ₐ[k] L), φ a ≠ 0 →
    let f := pullback.snd z (Spec.map (CommRingCat.ofHom φ.toRingHom))
    SmoothGeneralType f ∧ ClosedProjective f

def GeometricSpread (k : Type) [Field k] : Prop :=
  ∀ (D : Scheme.{0}) (δ : D ⟶ ptSpec k), LocallyOfFiniteType δ → QuasiCompact δ →
    IsSeparated δ → ∀ [Algebra k ℂ], ComplexMap δ → Nonempty (ProjectiveSpread δ)

theorem spread_of_projective [NumberField k]
    (sp : GeometricSpread k) (charts : ProjectiveCharts) : SpreadInput k := by
  intro D δ hft hqc hs a hmap
  obtain ⟨M⟩ := sp D δ hft hqc hs hmap
  let := M.ring
  let := M.domain
  let := M.alg
  let := M.finiteType
  refine ⟨⟨M.R, M.U, M.Z, M.z, M.i,
    M.openImm, M.p, M.commutes, M.V, M.openImage, M.image, M.W, M.openBase,
    M.nonempty, M.meets, M.a, M.ne, ?_⟩⟩
  intro L _ _ _ φ hφ
  let : NumberField L := NumberField.of_module_finite k L
  obtain ⟨g, proj⟩ := M.fibers L φ hφ
  let : IsIntegral _ := g.integral
  exact ⟨g.integral, g, charts _ g.smooth g.positive proj⟩

end Q473.CountBridge
