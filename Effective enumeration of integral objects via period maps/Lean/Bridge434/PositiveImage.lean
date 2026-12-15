import GaloisMatchTransition
import PositiveOrbitOver
import PositiveLocalPoint
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  {s : List (𝓞 K)} {V W : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
  {δ : Datum D a} {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  (F : δ.Frame (jointBase K ≫ b))

theorem anchor_conjugate (h : K ≤ E) (σ : GK E) :
    OrbitChart.Rel (D := D) (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ F.anchor) F.anchor := by
  let τ : GK K := ⟨σ.val,(mem_GK K).mpr fun x hx => (mem_GK E).mp σ.property x (h hx)⟩
  let u := Spec.map (CommRingCat.ofHom σ.val.toRingHom)
  have hu : u ≫ jointBase K ≫ b = jointBase K ≫ b := by
    rw [← Category.assoc, show u ≫ jointBase K = jointBase K from galois_match_base K τ]
  exact ⟨F.transition u hu,F.transition_s u hu,F.transition_t u hu⟩

theorem image_descent (h : K ≤ E)
    (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (B n : ℕ) (hd : (NumberField.discr E).natAbs ≤ B)
    (hs : ∀ p : Nat.Primes, B < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)
    (w : Spec (CommRingCat.of qbar) ⟶ W)
    (T : Set (Spec (CommRingCat.of qbar) ⟶ W)) (ht : T.Finite) (hn : Nat.card T ≤ n)
    (horb : ∀ σ : GK E, OrbitChart.Rel (D := D)
      (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ F.anchor) F.anchor →
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ w ∈ T)
    (hloc : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p)
      (x : Spec (CommRingCat.of qbar) ⟶ D.U)
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      OrbitChart.Rel (D := D) x F.anchor →
      Spec.map (CommRingCat.ofHom ι) ≫ x =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z →
      ∀ g : localGal E ι, g.val ∈ inertia p →
        Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ x = x →
        Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ w = w) :
    let M := commonField B (n * Module.finrank ℚ E)
    ∃! y : Spec (CommRingCat.of M) ⟶ W, jointBase M ≫ y = w := by
  apply positive_orbit_descent E B n hd w T ht hn (fun σ => horb σ (anchor_conjugate F h σ))
  intro p hp ι g hg
  obtain ⟨x,z,hr,_,hz,hx⟩ := positive_local_anchor K s ι b hb F (hs p hp ι)
  exact hloc p hp ι x z hr hz g hg (hx (positiveLocalInertia h ι g hg))

#print axioms image_descent
end
end Positive

