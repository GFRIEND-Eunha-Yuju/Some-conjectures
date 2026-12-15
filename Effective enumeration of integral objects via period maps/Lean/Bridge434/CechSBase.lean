import CechOpenEverywhere
import CechFiniteChart
import IntSBase

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence.Arith Bridge434.Inertia Q478.External
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
abbrev algebraTower (R T F : Type) [CommRing R] [CommRing T] [CommRing F]
    [Algebra R T] [Algebra R F] [Algebra T F] := IsScalarTower R T F

def restrictPoint {R T A F : Type} [CommRing R] [CommRing T] [CommRing A] [CommRing F]
    [Algebra R T] [Algebra R A] [Algebra R F] [Algebra T A] [Algebra T F]
    (ha : IsScalarTower R T A) (hf : IsScalarTower R T F) (φ : A →ₐ[T] F) :
    A →ₐ[R] F := by
  letI := ha
  letI := hf
  exact φ.restrictScalars R

variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  [Algebra K E] [IsGalois K E] {ι : Type} (A : ι → Type)
  [∀ i, CommRing (A i)] [∀ i, Algebra (𝓞 K) (A i)]
  {U : Scheme.{0}} (s : List (𝓞 K)) (q : U ⟶ (placeOpen K s).toScheme) (c : ∀ i, Spec (CommRingCat.of (A i)) ⟶ U)
  (L : ι → IntermediateField K E)
  [LocallyOfFiniteType q] [∀ i, LocallyOfFiniteType (c i)]
  [Algebra (𝓞 K) (intSBase s)]
  [∀ i, Algebra (intSBase s) (A i)] [∀ i, Algebra (intSBase s) (L i)]
  [ta : ∀ i, IsScalarTower (𝓞 K) (intSBase s) (A i)]
  [tl : ∀ i, algebraTower (𝓞 K) (intSBase s) (L i)]
  (φ : ∀ i, A i →ₐ[intSBase s] L i)

theorem sbase_everywhere (hs : ∃ a ∈ s, a ≠ 0)
    (hc : ∀ i, (c i ≫ q) ≫ (placeOpen K s).ι = affineMap (𝓞 K) (A i))

    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ i, ∃ (p : Ideal (𝓞 (L i))) (_ : p.IsPrime), p.LiesOver v.asIdeal ∧
        p.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A i →+* (localAlgebra (F := L i) ℤ p), ∀ z, (ψ z : L i) = φ i z) :
    ∃ (I : Finset (Place (placeOpen K s).ι)) (f : Place (placeOpen K s).ι → ι)
      (X : I → Scheme.{0}) (a : (∐ X) ⟶ (placeOpen K s).toScheme) (z : (∐ X) ⟶ U),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, ∃ g : Spec (CommRingCat.of (L (f i.val))) ⟶ X i,
        g ≫ Sigma.ι X i ≫ z = pointMap (restrictPoint (ta (f i.val)) (tl (f i.val)) (φ (f i.val))) ≫ c (f i.val) ∧
        IsPullback g (affineMap K (L (f i.val))) (Sigma.ι X i ≫ a ≫ (placeOpen K s).ι) (affineMap (𝓞 K) K) := by
  classical
  choose S hS using fun i => finite_chart ((c i ≫ q) ≫ (placeOpen K s).ι) (hc i)
  exact open_everywhere A s q c L (fun i => restrictPoint (ta i) (tl i) (φ i)) hs hc S hS h

#print axioms sbase_everywhere
end
end Bridge434.Cech


