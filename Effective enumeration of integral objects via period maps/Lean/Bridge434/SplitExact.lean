import SplitBatch
import CrossGaugeTwist
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {z : Spec (CommRingCat.of qbar) ⟶ D.U} {L : Batch D}

theorem Batch.Correct.exists_frame (h : L.Correct b z) (j : Fin L.t) :
    letI := L.nf
    letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
    (L.f j).Realized s b := by
  letI := L.nf
  letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  exact (h.2.2 (L.f j)).1.mpr ⟨j,Twist.gauge_refl _⟩

theorem Batch.Correct.unique_row (h : L.Correct b z)
    {V : Scheme.{0}} {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
    {δ : Datum D a} (F : δ.Frame (jointBase K ≫ b)) (hz : F.anchor = z) :
    letI := L.nf
    letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
    ∃ G : δ.Frame (affineMap K L.M ≫ b), G.anchor = L.x ∧
      ∃ c : Twist K D L.x, (∀ σ, G.galoisArrow σ = c.arrow σ) ∧
        ∃! j, c.Gauge (L.f j) := by
  letI := L.nf
  letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  obtain ⟨G,hG,_⟩ := h.2.1 δ F hz
  have hA : G.anchor = L.x := by
    apply (cancel_epi (jointBase L.M)).mp
    rw [h.1,← hz,← hG,Datum.Frame.anchor_pull]
  have hC : ∃ c : Twist K D L.x, ∀ σ, G.galoisArrow σ = c.arrow σ := by
    rw [← hA]
    exact ⟨Datum.Frame.galoisTwist (K := K) (M := L.M) (b := b) G,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := hC
  obtain ⟨j,hj⟩ := (h.2.2 c).1.mp ⟨V,a,inferInstance,inferInstance,δ,G,hA,hc⟩
  exact ⟨G,hA,c,hc,j,hj,fun i hi => (h.2.2 c).2 i j hi hj⟩

#print axioms Batch.Correct.unique_row
end
end ZeroJoin
