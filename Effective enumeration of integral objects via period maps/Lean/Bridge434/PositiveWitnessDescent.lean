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

theorem witness_descent (h : K ≤ E)
    (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (B n : ℕ) (hd : (NumberField.discr E).natAbs ≤ B)
    (hs : ∀ p : Nat.Primes, B < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)
    (w : Spec (CommRingCat.of qbar) ⟶ W)
    (G : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Spec (CommRingCat.of qbar) ⟶ W))
    (stable : ∀ (σ : GK E) x y, y ∈ G x →
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ y ∈
        G (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x))
    (safe : ∀ x, OrbitChart.Rel (D := D) x F.anchor → w ∈ G x)
    (size : ∃ H : Witness (Spec (CommRingCat.of qbar) ⟶ W) n,
        ∀ y ∈ G F.anchor, ∃ u v, H.holds y u v)
    (charts : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p)
      (x : Spec (CommRingCat.of qbar) ⟶ D.U)
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      OrbitChart.Rel (D := D) x F.anchor →
      Spec.map (CommRingCat.ofHom ι) ≫ x =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z →
      ∃ (H : Witness (Spec (CommRingCat.of qbar) ⟶ W) n) (u v : Fin n → qbar),
        (∀ i, ‖ι (u i)‖ ≤ 1) ∧ (∀ i, ‖ι (v i)‖ ≤ 1) ∧ H.holds w u v ∧
        ∀ σ : GK E, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x →
          H.holds (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ w)
            (fun i => σ.val (u i)) (fun i => σ.val (v i))) :
    let M := commonField B (n * Module.finrank ℚ E)
    ∃! y : Spec (CommRingCat.of M) ⟶ W, jointBase M ≫ y = w := by
  obtain ⟨H,hH⟩ := size
  obtain ⟨ht,hn⟩ := H.bound _ hH
  apply image_descent F h hb B n hd hs w (G F.anchor) ht hn
  · exact fun σ _ => conjugate_graph F h G w stable safe σ
  intro p hp ι x z hr hz g hg hx
  obtain ⟨J,u,v,hu,hv,hw,hj⟩ := charts p hp ι x z hr hz
  exact J.fixed ι g.val hg w _ u v hu hv hw (hj (resK E ι g) hx)

#print axioms witness_descent
end
end Positive
