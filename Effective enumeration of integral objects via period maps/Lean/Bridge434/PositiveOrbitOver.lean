import PositiveOrbit

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
open scoped Topology
namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

variable {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]

def positiveLocalInertia (hKF : K ≤ F) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) (g : localGal F ι) (hg : g.val ∈ inertia p) :
    localInertia K ι :=
  ⟨g.val, hg, (mem_localGal K ι).mpr ((mem_GK K).mpr fun x hx =>
    (mem_GK F).mp ((mem_localGal F ι).mp g.property) x (hKF hx))⟩

theorem positive_orbit_over (hKF : K ≤ F) (B n : ℕ)
    (hB : (NumberField.discr F).natAbs ≤ B)
    {W S : Scheme.{0}} (f : W ⟶ S) (b : Spec (CommRingCat.of K) ⟶ S)
    (x : Spec (CommRingCat.of qbar) ⟶ W) (hb : x ≫ f = jointBase K ≫ b)
    (T : Set (Spec (CommRingCat.of qbar) ⟶ W)) (ht : T.Finite) (hn : Nat.card T ≤ n)
    (hx : ∀ σ : GK F, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x ∈ T)
    (hu : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localInertia K ι, Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ x = x) :
    let M := commonField B (n * Module.finrank ℚ F)
    ∃ hFM : F ≤ M, ∃! y : Spec (CommRingCat.of M) ⟶ W,
      jointBase M ≫ y = x ∧ y ≫ f = jointMap (hKF.trans hFM) ≫ b := by
  let M := commonField B (n * Module.finrank ℚ F)
  letI := ht.fintype
  haveI : Nonempty T := ⟨⟨_, hx 1⟩⟩
  have hn' : 1 ≤ n := Nat.card_pos.trans_le hn
  have hFM : F ≤ M := lift_le_common F F le_rfl B _ (by
    simpa using Nat.mul_le_mul_right (Module.finrank ℚ F) hn') hB (fun _ _ _ => rfl)
  obtain ⟨y, hy, huniq⟩ := positive_orbit_descent F B n hB x T ht hn hx
    (fun p hp ι g hg => hu p hp ι (positiveLocalInertia hKF ι g hg))
  refine ⟨hFM, y, ⟨hy, ?_⟩, fun z hz => huniq z hz.1⟩
  apply (cancel_epi (jointBase M)).mp
  rw [← Category.assoc, hy, hb, ← Category.assoc, joint_comp]

#print axioms positive_orbit_over
end Bridge434.Cech
