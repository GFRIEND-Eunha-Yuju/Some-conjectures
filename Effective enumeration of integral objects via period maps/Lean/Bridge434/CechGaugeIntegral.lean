import CechGaugeIndex
import CechGaugePlace

open AlgebraicGeometry CategoryTheory NumberField IntermediateField Q478.Forms
open Bridge434.Inertia
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 4700000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M] [NumberField K] [NumberField M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {c d : Twist K D x}
  {B C : Type}
  (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (t : C ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  {A : Type} [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A)

def integralSheets (c : Twist K D x)
    (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
    (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A) (v : Ideal (𝓞 K)) : Prop :=
  letI := c.indexAction r
  ∃ b : B, ∃ (p : Ideal (𝓞 (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b))))
    (_ : p.IsPrime), p.LiesOver v ∧ p.ramificationIdx (𝓞 K) = 1 ∧
    ∀ z ∈ (l.map (c.sourceSheets r (c.indexAction_apply r) i)).map
      (sheetEvaluation K M b), integralAt p z

theorem integralSheets_iff (c : Twist K D x) (v : Ideal (𝓞 K)) :
    letI := c.indexAction r
    c.integralSheets r i l v ↔ ∃ b : B,
      goodSheet v (MulAction.stabilizer (M ≃ₐ[K] M) b) l (sourceCoord r i b) := by
  letI := c.indexAction r
  exact exists_congr fun b =>
    (goodSheet_iff v b l (c.sourceSheets r (c.indexAction_apply r) i)).symm

theorem Gauge.integralSheets_iff (g : c.Gauge d) (v : Ideal (𝓞 K)) :
    c.integralSheets r i l v ↔ d.integralSheets t i l v := by
  letI := c.indexAction r
  letI := d.indexAction t
  obtain ⟨e, he, _, hcoord⟩ := g.indexEquiv r t
  rw [Twist.integralSheets_iff r i l c, Twist.integralSheets_iff t i l d]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨e b, ?_⟩
    rw [sheet_stabilizer_eq e he b, hcoord A i b]
    exact hb
  · rintro ⟨u, hu⟩
    obtain ⟨b, rfl⟩ := e.surjective u
    rw [sheet_stabilizer_eq e he b, hcoord A i b] at hu
    exact ⟨b, hu⟩

#print axioms Gauge.integralSheets_iff
end
end Bridge434.Cech.Twist
