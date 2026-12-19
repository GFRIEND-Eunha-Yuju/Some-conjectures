import PositiveChartWitness
import PositiveMatrixPoly
import PositiveGraphValid
import PositiveProjectiveNorm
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

def graph_of_matrices {B n r m k l : ℕ} {R U : Type} [CommRing R] [CommRing U]
    (f : R →+* qbar) (hf : ∀ p : Nat.Primes, B < p.val → ∀ ι : qbar →+* Qpbar p,
      ∀ c, ‖ι (f c)‖ ≤ 1)
    (aU : D.U ⟶ Spec (CommRingCat.of U)) (t : Fin k → U)
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) R)
    (G : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Fin r → qbar))
    (stable : ∀ (σ : GK E) x y, y ∈ G x →
      (fun i => σ.val (y i)) ∈ G (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x))
    (H : (Spec (CommRingCat.of qbar) ⟶ D.U) → Fin m → Witness (Fin r → qbar) n)
    (equiv : ∀ x i w u v, (H x i).holds w u v → ∀ σ : GK E,
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x →
      (H x i).holds (fun j => σ.val (w j)) (fun j => σ.val (u j)) (fun j => σ.val (v j)))
    (cover : ∀ x, ∃ Y : Fin m → qbar, Y ≠ 0 ∧ ∀ i, Y i ≠ 0 → ∀ w ∈ G x,
      ∃ u v, (H x i).holds w u v ∧ ∃ L : Fin l → qbar, L ≠ 0 ∧
        ∀ (s : Bool) j a, (if s then u j else v j) * L a =
          ∑ b, (C i s j a b).eval₂ f (Sum.elim
            (fun z => (Spec.preimage (x ≫ aU)).hom (t z))
            (fun z => Y z / Y i)) * L b) :
    Graph D E B n r := by
  apply graph_of_charts G stable H equiv
  intro x
  obtain ⟨Y,hY,hy⟩ := cover x
  refine ⟨Y,hY,?_⟩
  intro i hi w hw
  obtain ⟨u,v,h,L,hL,he⟩ := hy i hi w hw
  refine ⟨u,v,h,?_⟩
  intro p hp ι z hz hint
  let X := Sum.elim (fun j => (Spec.preimage (x ≫ aU)).hom (t j)) (fun j => Y j / Y i)
  have hx : ∀ j, ‖ι (X j)‖ ≤ 1 := by
    rintro (j|j)
    · exact positive_local_norm ι x z hz aU (t j)
    · exact hint j
  have hq (s : Bool) (j : Fin n) := positive_matrix_poly ι f (hf p hp ι) X hx
    L hL (C i s j) (if s then u j else v j) (he s j)
  exact ⟨hq true,hq false⟩

#print axioms graph_of_matrices
end
end Positive
