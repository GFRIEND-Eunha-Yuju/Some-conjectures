import Q473.Variety.Continuous

/-! Analytic topology via the functor of points. Finite-type affine test schemes
carry the topology of pointwise convergence on their complex points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety
open Q473.ModelBridge

variable {K : Type} [Field K]

/-- A finite-type affine test scheme over the geometric base. -/
structure AffineTest (K : Type) [Field K] where
  R : CommRingCat
  p : Spec R ⟶ Spec (.of (AlgebraicClosure K))
  ft : LocallyOfFiniteType p

namespace AffineTest
variable (T : AffineTest K) (ι : AlgebraicClosure K →+* ℂ)

abbrev test : Over (Spec (.of K)) :=
  Over.mk (T.p ≫ (geometricSpec K).hom)

def overGeometric : T.test ⟶ geometricSpec K := Over.homMk T.p rfl

/-- Simultaneous coordinate values of a complex point of the affine test scheme. -/
def Parameters := { f : T.R ⟶ CommRingCat.of ℂ //
  Spec.map f ≫ T.p = Spec.map (CommRingCat.ofHom ι) }

instance : TopologicalSpace (T.Parameters ι) :=
  TopologicalSpace.induced (fun f : T.Parameters ι => fun r : T.R => f.val.hom r) inferInstance

def atPoint (f : T.Parameters ι) :
    Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶ T.test :=
  Over.homMk (Spec.map f.val) (by
    change Spec.map f.val ≫ T.p ≫ (geometricSpec K).hom =
      Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom
    unfold geometricSpec
    rw [← Category.assoc, f.property])

def complexBase (ι : AlgebraicClosure K →+* ℂ) :
    Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶ geometricSpec K :=
  Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl

theorem atPoint_overGeometric (f : T.Parameters ι) :
    T.atPoint ι f ≫ T.overGeometric = complexBase ι := by
  ext1
  exact f.property

def evaluate {A : AbelianVariety K} (x : A.sections T.test) (f : T.Parameters ι) :
    A.ComplexPoints ι := A.restrict (T.atPoint ι f) x

end AffineTest

namespace AbelianVariety
variable (A : AbelianVariety K) (ι : AlgebraicClosure K →+* ℂ)

/-- The final topology for all algebraic families parametrised by affine
schemes of finite type over the algebraic closure. -/
def analyticTopology : TopologicalSpace (A.ComplexPoints ι) where
  IsOpen U := ∀ (T : AffineTest K) (x : A.sections T.test),
    IsOpen ((T.evaluate ι x) ⁻¹' U)
  isOpen_univ := by
    intro T x
    exact isOpen_univ
  isOpen_inter U V hU hV := by
    intro T x
    exact (hU T x).inter (hV T x)
  isOpen_sUnion s hs := by
    intro T x
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion (fun u hu => hs u hu T x)

theorem complex_continuous (F : GeometricEndFamily A) :
    letI := A.analyticTopology ι
    Continuous (F.complex ι) := by
  letI := A.analyticTopology ι
  apply continuous_def.mpr
  intro U hU T x
  have eq : F.complex ι ∘ (T.evaluate ι x) =
      T.evaluate ι (F.app T.test T.overGeometric x) := by
    funext f
    have h := F.natural (T.atPoint ι f) T.overGeometric x
    rw [T.atPoint_overGeometric] at h
    exact h
  rw [← Set.preimage_comp, eq]
  exact hU T _

end AbelianVariety

/-- The only analytic comparison datum is a topological group isomorphism. -/
def AnalyticUniformisation (A : AbelianVariety K) : Prop :=
  ∃ (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)),
    letI := A.analyticTopology ι
    Continuous e ∧ Continuous e.symm

theorem AnalyticUniformisation.continuous_action {A : AbelianVariety K}
    (h : AnalyticUniformisation A) : ContinuousTorusAction A := by
  obtain ⟨ι, e, he, hinv⟩ := h
  letI := A.analyticTopology ι
  exact ⟨ι, e, fun F => he.comp ((A.complex_continuous ι F).comp hinv)⟩

theorem AnalyticUniformisation.integral {A : AbelianVariety K}
    (h : AnalyticUniformisation A) : HasIntegralTorusAction A :=
  h.continuous_action.integral

end Q473.Variety
