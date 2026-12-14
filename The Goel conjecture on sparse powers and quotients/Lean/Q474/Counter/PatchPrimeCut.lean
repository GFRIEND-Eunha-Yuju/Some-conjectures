import Q474.Counter.PatchOrbit
import Q474.Counter.PatchDescent
import Q474.Arithmetic.TorusPrimeCut

open Q474.Geometry Q474.Arithmetic Q474.Decision Q474.Decision.FieldCode
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField

namespace Q474.Counter
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K} {n : ℕ}

set_option maxHeartbeats 3200000 in
theorem patch_prime_cut (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs) (e : K ≃+* L)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, p i ≠ 0)
    (hgmem : ∀ i, g i ∈ xs) (hglen : Fintype.card α ≤ xs.length)
    (hcmem : ∀ i, ∀ u : ↥(p i).coeff.support, (p i).coeff u.val ∈ xs)
    (hclen : ∑ i, (p i).coeff.support.card ≤ xs.length)
    (l E H : ℕ) (hH : 0 < H)
    (hdeg : ∀ i, (∑ u : ↥(p i).coeff.support, (u.val none).natAbs) ≤ E) :
    ∃ d, familyGraphRate ((rel,ps),l) = Part.some d ∧ 0 < (1 : ℚ) / (d : ℚ) ∧
      ∀ P : ℕ, 0 < P → H ∣ P → ∀ C : ℕ,
      ∃ N, familyGraphCut (((rel,ps),P),l,E,C) = Part.some N ∧
      ∀ (X : Scheme.{0}) (π : X ⟶ Sp K) (A D : Set X)
        (first : Homogeneous π A) (second : Homogeneous π D)
        (k : ℕ) (r : (Bool × Option α) ≃ Fin k)
        (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
        (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
      PatchBound P us first.equations 1 →
      PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i))) →
      ∀ B : ℕ, (∀ m : ℕ, B < m →
        (∀ j, torusEvaluation (orbitTuple g hg m) (p j) ≠ 0) ∧
        ∃ x : X.pt L, (π.pt x).toRingHom = e.toRingHom ∧
        (∀ j w, first.embedding.Rep x w → w j = 1 →
          ∀ q ∈ us j, q.eval₂ e.toRingHom (Sum.elim (patchOrbit e.toRingHom g hg m ∘ r.symm) w) = 0) ∧
        (∀ j w, second.embedding.Rep x w → w j = 1 →
          ∀ q ∈ vs j, q.eval₂ e.toRingHom (Sum.elim (patchOrbit e.toRingHom g hg m ∘ r.symm) w) = 0) ∧
        (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
          (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) ≤
          (l : ℝ) * Contact.count (π := π) (D := A) (Sum.inr first) x +
            Contact.count (π := π) (D := D) (Sum.inr second) x +
            ((l : ℝ) + 1) * (normalizedLogDiscriminant L + (1 / (d : ℝ)) *
              projectiveHeight (fun i : Option (Option α) =>
                i.elim 1 (fun j => (orbitTuple g hg m j : K)))) + C) →
        TorusPrimeCut g hg p H (max B N) := by
  obtain ⟨d,hd,hpos,hcut⟩ := familyGraph_patches hgen ha hr hx e g hg hind
    (fun i => (p i).coeff.support)
    (fun i => Finsupp.support_nonempty_iff.mpr (fun h => hp i (AddMonoidAlgebra.coeff_eq_zero.mp h)))
    (fun i => (p i).coeff) hgmem hglen hcmem hclen l
  refine ⟨d,hd,hpos,?_⟩
  intro P hP hdiv C
  obtain ⟨N,hN,T,hT,hu,hisol⟩ := hcut P hP E C
  refine ⟨N,hN,?_⟩
  intro X π A D first second k r us vs hb hc B hgraph m hm i hi
  obtain ⟨hmB,hmN⟩ := max_lt_iff.mp hm
  have hm0 := Nat.zero_lt_of_lt hmN
  obtain ⟨hz,x,hx',hfirst,hsecond,hh⟩ := hgraph m hmB
  let z := fun j => torusEvaluation (orbitTuple g hg m) (p j)
  have hheight := torus_height g hg m hm0
  simp only [stratumUnits_eval, Scheme.pt.pt_id, torusOrbit, Sp.toRingHom_pt,
    torusEvaluation_basis] at hheight
  refine descend_patch_prime e z i hH hdiv hP hT
    (hisol i hi (hdeg i) m hmN (fun j => e (z j))
      (fun j => (map_ne_zero_iff _ e.injective).mpr (hz j))
      (fun j => patchOrbit_expansion e.toRingHom g hg m hm0 (p j)) _ hheight
      X π A D first second k us vs _ _ hb hc x hx' (patchOrbit e.toRingHom g hg m ∘ r.symm)
      ?_ ?_ ?_ hfirst hsecond hh)
  · intro v hv ht j
    exact patchOrbit_integral e.toRingHom g hg m hm0 v ht
      (fun u => (hu v hv _ (hgmem u)).2 (hg u)) (r.symm j)
  · exact MvPolynomial.eval₂_one _ _
  · rw [MvPolynomial.eval₂_rename]
    have he : (patchOrbit e.toRingHom g hg m ∘ r.symm) ∘ r = patchOrbit e.toRingHom g hg m := by
      funext j
      simp
    rw [he]
    exact patchOrbit_product e.toRingHom g hg m p

end Q474.Counter
