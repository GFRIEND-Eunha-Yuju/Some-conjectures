import PositiveVector
import PositiveWitness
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

theorem vector_descent {r : ℕ} (h : K ≤ E)
    (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (B n : ℕ) (hd : (NumberField.discr E).natAbs ≤ B)
    (hs : ∀ p : Nat.Primes, B < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)
    (w : Fin r → qbar)
    (G : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Fin r → qbar))
    (stable : ∀ (σ : GK E) x y, y ∈ G x →
      (fun i => σ.val (y i)) ∈
        G (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x))
    (safe : ∀ x, OrbitChart.Rel (D := D) x F.anchor → w ∈ G x)
    (size : ∃ H : Witness (Fin r → qbar) n,
        ∀ y ∈ G F.anchor, ∃ u v, H.holds y u v)
    (charts : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p)
      (x : Spec (CommRingCat.of qbar) ⟶ D.U)
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      OrbitChart.Rel (D := D) x F.anchor →
      Spec.map (CommRingCat.ofHom ι) ≫ x =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z →
      ∃ (H : Witness (Fin r → qbar) n) (u v : Fin n → qbar),
        (∀ i, ‖ι (u i)‖ ≤ 1) ∧ (∀ i, ‖ι (v i)‖ ≤ 1) ∧ H.holds w u v ∧
        ∀ σ : GK E, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x →
          H.holds (fun i => σ.val (w i))
            (fun i => σ.val (u i)) (fun i => σ.val (v i))) :
    ∀ i, (w i : ℂ) ∈ commonField B (n * Module.finrank ℚ E) := by
  obtain ⟨H,hH⟩ := size
  obtain ⟨ht,hn⟩ := H.bound _ hH
  apply positive_vector E B n hd w (G F.anchor) ht hn
  · intro σ
    letI := positivePointAction E D.U
    have he : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (σ⁻¹).val.toRingHom) ≫ F.anchor = F.anchor :=
      smul_inv_smul σ F.anchor
    have hh := stable σ _ w (safe _ (anchor_conjugate F h σ⁻¹))
    rw [he] at hh
    exact hh
  intro p hp ι g hg i
  obtain ⟨x,z,hr,_,hz,hx⟩ := positive_local_anchor K s ι b hb F (hs p hp ι)
  obtain ⟨J,u,v,hu,hv,hw,hj⟩ := charts p hp ι x z hr hz
  exact congrFun (J.fixed ι g.val hg w _ u v hu hv hw
    (hj (resK E ι g) (hx (positiveLocalInertia h ι g hg)))) i

#print axioms vector_descent
end
end Positive
