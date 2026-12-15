import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Deep.Et.Detect
import OAI.NumberTheory.Transcendence.Deep.Artin.Arch

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

def resolvePushStalkEquiv {T : Scheme.{0}} (q : T ⟶ Sp ℂ) (C : Cx) :
    (((EtSite.map q).pushCx (CxSh.const (EtSite T) C)).stalk
      (Arch.toGeomPt (⟨𝟙 _⟩ : (Sp ℂ).pt ℂ))).E 0 ≃ LocallyConstant T (C.E 0) := by
  let x := Arch.toGeomPt (⟨𝟙 _⟩ : (Sp ℂ).pt ℂ)
  have hx : (EtSite (Sp ℂ)).IsCenter x := (isStrictCenter_field x.center).etCenter
  exact (Equiv.ofBijective _ ((EtSite.map q).pushToStalk_bijective
    (CxSh.const (EtSite T) C) hx 0)).symm.trans
      (EtSite.constGlobalEquiv (K := C.E 0) T).symm

end
end Positive
