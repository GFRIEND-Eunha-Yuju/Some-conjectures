import CechGaugeIntegral
import IntLocalEquiv

open AlgebraicGeometry CategoryTheory NumberField IntermediateField Q478.Forms
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U}
  {B C : Type} {A : Type} [CommRing A]

def Passes (c : Twist K D x) (s : List (𝓞 K))
    (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
    (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A) : Prop :=
  ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → c.integralSheets r i l v.asIdeal

variable (s : List (𝓞 K))
  (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (t : C ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A)

theorem Gauge.passes_iff {c d : Twist K D x} (g : c.Gauge d) :
    c.Passes s r i l ↔ d.Passes s t i l :=
  forall_congr' fun v => forall_congr' fun _ => g.integralSheets_iff r t i l v.asIdeal

variable [IsGalois K M] (hi : ∀ y : K, (algebraMap K M y : ℂ) = (y : ℂ))

include hi in
theorem passes_of_local (c : Twist K D x)
    (h : ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p),
      (¬ ∀ a ∈ s, a ∈ (finPlace K ι).asIdeal) →
      ∃ b : B, (∀ g : localInertia K ι, c.move (intLocalRestrict K M hi ι g) (r b) = r b) ∧
        ∀ a ∈ l, ‖ι (inclQbar M (sourceCoord r i b a))‖ ≤ 1) :
    c.Passes s r i l := by
  letI := c.indexAction r
  intro v hv
  obtain ⟨ι,hι⟩ := exists_finPlace K v
  obtain ⟨b,hb,hx⟩ := h v.resPrime ι (by rwa [hι])
  refine ⟨b, (intLocalCoordinates_iff K M hi b
    ((l.map (c.sourceSheets r (c.indexAction_apply r) i)).map (sheetEvaluation K M b)) v).mpr
    ⟨v.resPrime,ι,hι,?_,?_⟩⟩
  · intro g
    apply r.injective
    exact (c.indexAction_apply r _ b).trans (hb g)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact hx a ha

#print axioms Gauge.passes_iff
#print axioms passes_of_local
end
end Bridge434.Cech.Twist
