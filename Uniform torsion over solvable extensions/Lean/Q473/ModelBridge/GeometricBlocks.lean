import Q473.ModelBridge.SimpleModule

/-! The geometric summands and the projection and inclusion identities
of an isogeny decomposition. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
  {P : AbelianVariety (AlgebraicClosure K)}

structure GeometricIsogenyFactors (A : AbelianVariety K)
    (P : AbelianVariety (AlgebraicClosure K)) where
  I : Type
  [finite : Fintype I]
  X : I → GeometricSimpleFactor A
  count : I → ℕ
  n : ℕ
  pos : 0 < n
  proj : ∀ b, Fin (count b) → GroundMap P (X b).B
  inc : ∀ b, Fin (count b) → GroundMap (X b).B P
  sum : groundSum (fun b => groundSum (fun i =>
    (inc b i).comp (proj b i))) = GroundMap.times P n
  diag : ∀ b i, (proj b i).comp (inc b i) = GroundMap.times (X b).B n
  off : ∀ b i j, i ≠ j → (proj b i).comp (inc b j) = groundZero _ _
  distinct : ∀ b c, b ≠ c → ∀ h : GroundMap (X c).B (X b).B, h = groundZero _ _

attribute [instance] GeometricIsogenyFactors.finite

/-- No order, action on homology or splitting algebra is required in the
geometric isogeny decomposition. -/
def GeometricIsogenyDecomposition : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∀ P : PullbackModel A (geometricSpec K).hom,
      Nonempty (GeometricIsogenyFactors A P.variety)

def GeometricIsogenyFactors.toIsogenyFactors (s : GeometricIsogenyFactors A P)
    (R : ∀ b, SimpleCoordinates (s.X b).B) : IsogenyFactors A P := by
  classical
  exact {
    I := s.I
    X := fun b => (s.X b).toData (R b)
    count := s.count
    n := s.n
    pos := s.pos
    proj := s.proj
    inc := s.inc
    sum := s.sum
    diag := s.diag
    off := s.off
    distinct := s.distinct
    allEnds := fun b f => ⟨simpleEnd (s.X b).B f, rfl⟩
    splits := fun b => (s.X b).toData_splits (R b) }

end Q473.ModelBridge
