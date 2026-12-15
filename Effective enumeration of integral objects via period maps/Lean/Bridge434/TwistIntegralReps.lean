import TwistIntegral
import TwistReps
import CechGaugeIntegral
import IntSheets
open AlgebraicGeometry CategoryTheory Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Bridge434.Cech
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_integral_twist_reps :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
      (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ))
      (x : Spec (CommRingCat.of M) ⟶ D.U), nfData K ⟶ₑ nfData M ⟶ₑ
      INPUT s : List (𝓞 K), INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})
        (A : Type) [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A),
      getE (fun j => ⇑(e j)) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      getE (fun j => l.map (Twist.sourceCoord r i j)) ⟶ₑ

      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      getE (r.symm ⟨x ≫ D.unit, by simp⟩) ⟶ₑ getE (arrowSource e r) ⟶ₑ
      SOME (k : ℕ) (f : Fin k → Twist K D x),
        ensureE (∀ c : Twist K D x,
          ((∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → c.integralSheets r i l v.asIdeal) ↔
            ∃ j, c.Gauge (f j)) ∧ ∀ j t, c.Gauge (f j) → c.Gauge (f t) → j = t)
          (getE k ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro S D _ K M _ _ _ _ hi x hK hM s n m e r A _ i l he hj hl ho hp hu hs
  eff_obtain k f hf (hc) := can_twist_reps S D K M x n (m+1) e r
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  let P := fun j => ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
    (f j).integralSheets r i l v.asIdeal
  eff_have hP : getE P
  · eff_intro j
    unfold P
    eff_apply can_twist_integral S D K M hi x s n m e r A i l (f j)
    all_goals eff
  eff_obtain u g := can_equiv_fin (Subtype P)
  · eff
  eff_use u
  eff_use fun j => f (g j).val
  eff_split
  · eff_split
    · eff
    · eff_change getE (fun j => (fun t => encodeTwist e r (f t)) (g j).val)
      eff
  intro c
  constructor
  · constructor
    · intro h
      obtain ⟨j,hj,_⟩ := hf c
      have p : P j := fun v hv => (hj.integralSheets_iff r r i l v.asIdeal).mp (h v hv)
      obtain ⟨a,ha⟩ := g.surjective ⟨j,p⟩
      refine ⟨a, ?_⟩
      change c.Gauge (f (g a).val)
      rw [ha]
      exact hj
    · rintro ⟨j,hj⟩ v hv
      exact (hj.integralSheets_iff r r i l v.asIdeal).mpr ((g j).property v hv)
  · intro j t h₁ h₂
    exact g.injective (Subtype.ext ((hf c).unique h₁ h₂))

#print axioms can_integral_twist_reps
end Bridge434.Cech
