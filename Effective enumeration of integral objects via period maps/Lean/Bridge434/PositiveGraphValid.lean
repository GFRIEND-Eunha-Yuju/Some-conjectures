import PositiveVectorDescent
import PositiveNode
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

structure Graph (D : Atlas (placeOpen K s).toScheme)
    (E : IntermediateField ℚ ℂ) [NumberField E] (B n r : ℕ) where
  values : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Fin r → qbar)
  stable : ∀ (σ : GK E) x y, y ∈ values x →
    (fun i => σ.val (y i)) ∈ values (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x)
  size : ∀ x, ∃ H : Witness (Fin r → qbar) n, ∀ y ∈ values x, ∃ u v, H.holds y u v
  charts : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p)
      (x : Spec (CommRingCat.of qbar) ⟶ D.U)
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      Spec.map (CommRingCat.ofHom ι) ≫ x =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z →
      ∀ w ∈ values x,
      ∃ (H : Witness (Fin r → qbar) n) (u v : Fin n → qbar),
        (∀ i, ‖ι (u i)‖ ≤ 1) ∧ (∀ i, ‖ι (v i)‖ ≤ 1) ∧ H.holds w u v ∧
        ∀ σ : GK E, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x →
          H.holds (fun i => σ.val (w i)) (fun i => σ.val (u i)) (fun i => σ.val (v i))

theorem graph_valid {U A C : Type} [CommRing U] [CommRing A] [CommRing C] [Algebra U A]
    {d j k B n r : ℕ} (T : ZeroJoin.Chart D U A C d j k) (h : K ≤ E)
    (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (hd : (NumberField.discr E).natAbs ≤ B)
    (hs : ∀ p : Nat.Primes, B < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)
    (G : Graph D E B n r) (P : (Fin r → qbar) → Prop)
    (lang : ∀ w, P w → ¬ ∀ i, (w i : ℂ) ∈ commonField B (n * Module.finrank ℚ E))
    {f g : Eqns k} (hf : Valid T b f) (sub : points g ⊆ points f)
    (cut : ∀ y, coordinates T y ∈ points f → coordinates T y ∉ points g →
      ∃ w, P w ∧ ∀ x, OrbitChart.Rel (D := D) x y → w ∈ G.values x) :
    Valid T b g := by
  refine ⟨fun x hx => hf.1 x (sub hx), ?_⟩
  intro V a _ _ δ F
  by_contra he
  obtain ⟨w,hw,safe⟩ := cut F.anchor (hf.2 δ F) he
  apply lang w hw
  apply vector_descent F h hb B n hd hs w G.values G.stable safe (G.size _)
  exact fun p hp ι x z hr hz => G.charts p hp ι x z hz w (safe x hr)

#print axioms graph_valid
end
end Positive
