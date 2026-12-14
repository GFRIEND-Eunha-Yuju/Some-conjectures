import Q474.OrbitPrefix
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
import OAI.NumberTheory.Vojta.FixedRank.Comparison
import OAI.NumberTheory.Vojta.Comparison.GeneralType

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace Q474
noncomputable section
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ sp K) [Smooth π] [IsProjective π]
    (D : X.IdealSheafData)

attribute [local instance] IsProjective.isProper

/-- The identity modification, a single nonempty patch, degree one. -/
def projectiveInput (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (contact : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty)
    (ε : ℚ) (he : 0 < ε) : Solvers.Problem where
  K := K
  X := X
  π := π
  proper := IsProjective.isProper π
  smooth := inferInstance
  integral := inferInstance
  D := D
  nc := nc
  err := A
  line := line
  big := big
  Y := X
  f := 𝟙 X
  integralY := inferInstance
  projective := by rw [Category.id_comp]; exact (Comparison.projective_iff π).mpr inferInstance
  patches := [patch]
  iso_over _ _ := by infer_instance
  nonempty := ⟨patch, by simp, hp⟩
  hKD := H.identity
  hA := G.identity
  contact := contact
  b := 1
  ε := ε
  degree_pos := le_rfl
  eps_pos := he

variable (nc : HasNormalCrossings D)
    (hbig : OAI.NumberTheory.Vojta.Geometry.Big
      (OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support))
    (H : Presentation (FixedRank.logCanonicalBundle π D))
    (contact : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty)

def orbitInput : Solvers.Problem :=
  let rep := FixedRank.represents_logCanonicalBundle π nc
  projectiveInput π D nc _ rep.line ((rep.big_iff π).mpr hbig)
    H H contact patch hp (1/2) (by norm_num)

theorem orbitInput_height (p : Lift (orbitInput π D nc hbig H contact patch hp)) :
    (orbitInput π D nc hbig H contact patch hp).hA.height p.lift =
      (orbitInput π D nc hbig H contact patch hp).hKD.height p.lift := rfl

end
end Q474
