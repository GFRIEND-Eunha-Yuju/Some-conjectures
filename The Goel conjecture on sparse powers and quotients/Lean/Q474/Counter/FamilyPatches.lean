import Q474.Counter.FamilyGraph
import Q474.Counter.PatchTotal
import Q474.Counter.JointPatches

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField

namespace Q474.Counter

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K} {n : ℕ}

set_option maxHeartbeats 2500000 in
theorem familyGraph_patches (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs) (e : K ≃+* L)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K)
    (hgmem : ∀ i, g i ∈ xs) (hglen : Fintype.card α ≤ xs.length)
    (hcmem : ∀ i, ∀ u : ↥(S i), c i u.val ∈ xs)
    (hclen : ∑ i, (S i).card ≤ xs.length) (l : ℕ) :
    ∃ d, familyGraphRate ((rel,ps),l) = Part.some d ∧ 0 < (1 : ℚ) / (d : ℚ) ∧
      ∀ P : ℕ, 0 < P → ∀ E C : ℕ,
      ∃ N, familyGraphCut (((rel,ps),P),l,E,C) = Part.some N ∧
      ∃ T : Finset (FinPlace L), (∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T) ∧
        (∀ v : FinPlace L, v ∉ T → ∀ u ∈ xs,
          v.abv (e u) ≤ 1 ∧ (u ≠ 0 → v.abv (e u) = 1)) ∧
        ∀ i : Fin n, 1 < ((S i).image (fun w => w ∘ some)).card →
        (∑ u : ↥(S i), (u.val none).natAbs) ≤ E → ∀ m : ℕ, N < m →
        ∀ z : Fin n → L, ∀ hz : ∀ r, z r ≠ 0,
        (∀ r, z r = ∑ u : ↥(S r), e (c r u.val) *
          ((m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) →
        ∀ H : ℝ, H ≤ Real.log m + (m : ℝ) * ∑ j, height (g j) →
        ∀ (X : Scheme.{0}) (π : X ⟶ Sp K) (A D : Set X)
          (first : Homogeneous π A) (second : Homogeneous π D) (k : ℕ)
          (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
          (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K))
          (f b : MvPolynomial (Fin k) K),
        PatchBound P us first.equations f → PatchBound P vs second.equations b →
        ∀ x : X.pt L, (π.pt x).toRingHom = e.toRingHom → ∀ t : Fin k → L,
        (∀ v : FinPlace L, v ∉ T → v.valuation L (m : L) = 1 →
          ∀ j, v.valuation L (t j) ≤ 1) →
        f.eval₂ e.toRingHom t = 1 → b.eval₂ e.toRingHom t = ∏ j, z j →
        (∀ j w, first.embedding.Rep x w → w j = 1 →
          ∀ p ∈ us j, p.eval₂ e.toRingHom (Sum.elim t w) = 0) →
        (∀ j w, second.embedding.Rep x w → w j = 1 →
          ∀ p ∈ vs j, p.eval₂ e.toRingHom (Sum.elim t w) = 0) →
        (∑ r, projectiveHeight (fun u : ↥(S r) =>
          (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) ≤
          (l : ℝ) * Contact.count (π := π) (D := A) (Sum.inr first) x +
            Contact.count (π := π) (D := D) (Sum.inr second) x +
              ((l : ℝ) + 1) * (normalizedLogDiscriminant L + (1 / (d : ℝ)) * H) + C →
        ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
          (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  obtain ⟨d,hd,hpos,hcut⟩ := familyGraph_correct hgen ha hr hx e g hg hind S hS c
    hgmem hglen hcmem hclen l
  refine ⟨d,hd,hpos,?_⟩
  intro P hP E C
  obtain ⟨N,hN,T,hT,hu,hisol⟩ := hcut P hP E C
  refine ⟨N,hN,T,hT,hu,?_⟩
  intro i hi hdeg m hm z hz he H hH X π A D first second k us vs f b hb hc x hx' t ht hf hg' hp hq h
  exact hisol i hi hdeg m hm z hz he H hH
    (total_of_patches first second hb hc hP (dvd_refl P) (dvd_refl P) T hT l m
      (Nat.zero_lt_of_lt hm) z hz x e.toRingHom hx' t ht hf hg' hp hq h)

end Q474.Counter
