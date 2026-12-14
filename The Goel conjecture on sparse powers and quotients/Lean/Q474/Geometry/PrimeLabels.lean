import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A family of nonassociated prime elements gives integral labelled
Cartier divisors with their original scheme structures. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

variable {R ι : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem sp_global_value {W : Scheme.{0}} [IsAffine W] (i : W ⟶ Sp R)
    (p : R) {F : Type} [Field F] (z : W.pt F) :
    (W.isoSpec.hom.pt z).toRingHom (i.appTop (Sp.global p)) = (i.pt z).toRingHom p := by
  change (W.toSpecΓ.pt z).toRingHom (i.appTop (Sp.global p)) = _
  rw [← Scheme.Hom.eval_spCoord, ← Scheme.Hom.eval_spCoord]
  apply congrArg z.eval
  funext x
  erw [Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
    Sp.raw_eq_germ, Scheme.Hom.mapOs_germOs]
  rfl

theorem prime_labels (p : ι → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    ∃ (Z : ι → Scheme.{0}) (j : ∀ i, Z i ⟶ Sp R),
      (∀ i, IsIntegral (Z i)) ∧ (∀ i, IsClosedImmersion (j i)) ∧
      (∀ i, (j i).ker.IsCartier) ∧
      (∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l)) ∧
      (∀ i, Set.range (j i) ≠ Set.univ) ∧
      (∀ i x, (j i).ker.stalk x = Ideal.span {Sp.raw (p i) x}) ∧
      ∀ (F : Type) [Field F] (z : (Sp R).pt F) (i : ι), z.support ∈ Set.range (j i) →
        z.toRingHom (p i) = 0 := by
  let I := fun i => Ideal.span ({p i} : Set R)
  have hI (i) : (I i).IsPrime := (Ideal.span_singleton_prime (hp i).ne_zero).mpr (hp i)
  let Z := fun i => Sp (R ⧸ I i)
  let j := fun i => Sp.map (Ideal.Quotient.mk (I i))
  have hj (i) : IsClosedImmersion (j i) := by
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) (I i)
  have supp (i) : ((Sp.ideal (I i)).support : Set (Sp R)) = Set.range (j i) := by
    rw [← Sp.ker_mk]
    exact (j i).support_ker.trans (j i).isClosedEmbedding.isClosed_range.closure_eq
  have hmem (i) (x : Sp R) : x ∈ Set.range (j i) ↔ p i ∈ x.asIdeal := by
    rw [← supp, SetLike.mem_coe, Sp.mem_support_ideal]
    unfold I
    rw [Ideal.span_singleton_le_iff_mem]
  let x₀ : Sp R := ⟨⊥, Ideal.isPrime_bot⟩
  have ha (i) : x₀ ∉ Set.range (j i) := fun h =>
    (hp i).ne_zero ((Ideal.mem_bot).mp ((hmem i x₀).mp h))
  have hcuts (i) : Cuts (j i).ker 1 (Sp.raw (p i)) := by
    refine ⟨fun x => (Sp R).regAt_𝒪.mpr (Sp.regAt_raw _ x), ?_⟩
    intro x
    unfold j
    rw [Sp.ker_mk, Sp.stalk_ideal]
    unfold I
    rw [Ideal.map_span, Set.image_singleton, Sp.raw_apply]
  refine ⟨Z, j, ?_, hj, ?_, ?_, ?_, fun i => (hcuts i).stalk, ?_⟩
  · intro i
    have := hI i
    exact inferInstanceAs (IsIntegral (Sp (R ⧸ I i)))
  · intro i
    have hu : x₀ ∉ (j i).ker.support := by
      unfold j
      rw [Sp.ker_mk]
      exact fun hx => ha i ((supp i).le hx)
    have hne := ((hcuts i).reg x₀).atGen_ne_zero ((hcuts i).isUnit_iff.mpr hu)
    apply (hcuts i).isCartier
    intro x
    apply mem_nonZeroDivisors_of_injective ((Sp R).toFn_injective x)
    apply mem_nonZeroDivisors_of_ne_zero
    rw [((hcuts i).reg x).toFn]
    exact mul_ne_zero ((1 : (Sp R).Line).coeff_ne_zero x) hne
  · intro i l hil h
    let x : Sp R := ⟨I i, hI i⟩
    have hi : x ∈ Set.range (j i) := (hmem i x).mpr (Ideal.subset_span (Set.mem_singleton _))
    have hdvd : p i ∣ p l := Ideal.mem_span_singleton.mp ((hmem l x).mp (h hi))
    exact hd i l hil ((hp i).irreducible.associated_of_dvd (hp l).irreducible hdvd)
  · intro i h
    exact ha i (h.symm ▸ Set.mem_univ _)
  · intro F _ z i hz
    have h := ((Sp.ideal (I i)).eval_ne_top_iff z).mpr ((supp i).ge hz)
    rw [Sp.eval_ideal] at h
    unfold I at h
    rw [Ideal.map_span, Set.image_singleton, Ne,
      Ideal.span_singleton_eq_top] at h
    exact not_ne_iff.mp (fun hn => h (isUnit_iff_ne_zero.mpr hn))

end Q474.Geometry
