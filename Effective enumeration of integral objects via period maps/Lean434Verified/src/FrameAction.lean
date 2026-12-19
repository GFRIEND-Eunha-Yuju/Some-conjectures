import ArrowField
import FrameFixed
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} [Etale a] [Surjective a]
  {d : Datum D a} {b : Spec (CommRingCat.of qbar) ⟶ S}
  {x : Spec (CommRingCat.of qbar) ⟶ D.U}

def fiberAction (K : IntermediateField ℚ ℂ) [NumberField K]
    (hb : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b)
    (hx : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x) :
    MulAction (GK K) {F : d.Frame b // F.anchor = x} where
  smul σ F := ⟨F.val.restrict _ (hb σ), by rw [anchor_pull, F.property, hx]⟩
  one_smul F := by
    apply Subtype.ext
    change F.val.restrict _ (hb 1) = F.val
    have e : Spec.map (CommRingCat.ofHom (1 : GK K).val.toRingHom) =
        𝟙 (Spec (CommRingCat.of qbar)) := Spec.map_id _
    exact Eq.trans (by congr 1) F.val.restrict_id
  mul_smul σ τ F := by
    apply Subtype.ext
    change F.val.restrict _ (hb (σ * τ)) = (F.val.restrict _ (hb τ)).restrict _ (hb σ)
    rw [restrict_comp]
    congr 1
    rw [← Spec.map_comp]
    rfl

#print axioms fiberAction
end
end Bridge434.Cech.Datum.Frame

