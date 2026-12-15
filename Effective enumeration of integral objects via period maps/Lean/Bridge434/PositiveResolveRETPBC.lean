import PositiveResolveRETAdj
import PositiveResolveRETBC
import PositiveResolveRETGlobal
import PositiveResolveRETCard
import OAI.NumberTheory.Transcendence.Deep.PBC.Constant

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolveProperFiber [EtProperBaseChange.{0}] {T N : Scheme.{0}}
    (q : T ⟶ N) [IsProper q] (hq : IntegralLLP q) (b : N.pt ℂ) :
    ConnectedSpace ↥(pullback q b.hom) := by
  let C := Cx.single 0 (ZMod 2)
  let p := Arch.toGeomPt (⟨𝟙 _⟩ : (Sp ℂ).pt ℂ)
  let sq := IsPullback.of_hasPullback q b.hom
  have lo : (CxSh.const (EtSite T) C).IsGE 0 := Et.coeff_isGE (ZMod 2) T
  have hi : (CxSh.const (EtSite T) C).IsLE 0 := fun _ => Cx.single.isLE
  have tors : (CxSh.const (EtSite T) C).IsTorsion :=
    Et.coeff_isTorsion (A := ZMod 2) isOfFinAddOrder_of_finite T
  have hbc := EtProperBaseChange.bc sq lo.boundedBelow tors
  let a := Equiv.ofBijective _ (retAdjBijective hq C (EtSite.map b.hom p))
  let d := retBCEquiv (EtSite.cart sq) C lo hi p (hbc p 0)
  let e := resolvePushStalkEquiv (pullback.snd q b.hom) C
  exact connected_lc_two singleTwoEquiv ⟨((a.trans d).trans e).symm⟩

#print axioms resolveProperFiber
end Positive
