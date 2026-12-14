import Q476.GrowthFiniteFieldData
import Q476.AlgoArithmetic

/-! The height computation in the orbit solver uses a single finite table
    of real algebraic numbers and an integral basis of the number field. -/

namespace Q476.Growth

open Algo

structure FiniteProjective (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  codes : NumberFieldCodes K
  P : NormalPoint K d
  charts : List (Fin d → PolyExpr (Fin d) K)
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n
  target : List (PolyExpr (Fin d) K)
  projected : List (List (PolyExpr (Fin d) K))
  b : ℕ
  degree : ℕ
  tripleCoeff : ℕ
  pairCoeff : ℕ
  hb : 1 ≤ b
  triplePos : 0 < tripleCoeff
  pairPos : 0 < pairCoeff

namespace FiniteProjective

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {d : ℕ}

def input (a : FiniteProjective K d) : ProjectiveInput K d :=
  a.codes.toFieldData.input a.P a.charts a.homogeneous a.target a.projected
    a.b a.degree a.tripleCoeff a.pairCoeff a.hb a.triplePos a.pairPos

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
  {s : ℕ} [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]
  {φ : K →+* L} {components : Fin s → DNF (Fin d) L}

/-- Only the component tests, geometric certificates, atlas and curve data
    remain as geometric inputs. No pointwise height routine is supplied. -/
theorem solve_correct (a : FiniteProjective K d) (degree : DegreeInput)
    (associated : a.b = degree.δ ^ degree.step.val)
    (g : ComponentLoci φ a.charts degree.step.val components)
    (certificate : degree.kernelGap a.b → a.input.Certificates degree.step.val g)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.input.atlas.coords a.input.atlas.decode a.charts f a.P)
    (models : ProjectiveInput.Models a.input
      (atlasOrbit_defined a.input.atlas.coords a.input.atlas.decode a.charts f a.P defined atlas)
      degree.step.val (componentTests φ a.charts degree.step.val components))
    (equations : List (MvPolynomial (Fin d) K)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (models.solve (models.verified g.geometry
      (certificate (degree.kernel_gap a.b associated)).graphs)) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval Q.val p = 0 :=
  ProjectiveInput.solve_arithmetic a.input degree associated g certificate f defined atlas
    models equations eqs n

end FiniteProjective

end Q476.Growth
