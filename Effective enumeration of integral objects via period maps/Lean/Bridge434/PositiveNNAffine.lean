import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem nn_affine {U W : Scheme.{0}} [IsIntegral U] [IsAffine W]
    (j : U ⟶ W) [QuasiCompact j] [QuasiSeparated j]
    (h : IsIntegrallyClosed Γ(U, ⊤)) (x : j.normalization) :
    IsDomain (j.normalization.Os x) ∧ IsIntegrallyClosed (j.normalization.Os x) := by
  haveI : IsAffine j.normalization := isAffine_of_isAffineHom j.fromNormalization
  letI := j.toNormalization.appTop.hom.toAlgebra
  have hi := (IntegralLLP.toNormalization j).appTop_injective
  haveI : IsDomain Γ(j.normalization, ⊤) := hi.isDomain _
  haveI : IsIntegrallyClosedIn Γ(j.normalization, ⊤) Γ(U, ⊤) :=
    (IntegralLLP.toNormalization j).ic_appTop
  haveI : FaithfulSMul Γ(j.normalization, ⊤) Γ(U, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  haveI : IsIntegrallyClosed Γ(j.normalization, ⊤) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ Γ(U, ⊤)
  let y : (⊤ : j.normalization.Opens) := ⟨x, trivial⟩
  have hV : IsAffineOpen (⊤ : j.normalization.Opens) := isAffineOpen_top _
  letI : Algebra Γ(j.normalization, ⊤) (j.normalization.Os x) :=
    j.normalization.presheaf.algebra_section_stalk y
  let P := (hV.primeIdealOf y).asIdeal
  haveI : IsLocalization.AtPrime (j.normalization.Os x) P := hV.isLocalization_stalk y
  exact ⟨IsLocalization.isDomain_of_atPrime _ P,
    isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors⟩

end Positive
