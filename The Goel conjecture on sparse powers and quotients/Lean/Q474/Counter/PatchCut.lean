import Q474.Counter.PatchRate

open Q474.Geometry Q474.Arithmetic Q474.Decision Q474.Decision.FieldCode
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField

namespace Q474.Counter
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α] {n : ℕ}

def PatchGraphTail (e : K ≃+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l d P C B : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ Sp K) (A D : Set X)
        (first : Homogeneous π A) (second : Homogeneous π D)
        (k : ℕ) (r : (Bool × Option α) ≃ Fin k)
        (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
        (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
      PatchBound P us first.equations 1 ∧
      PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i))) ∧
      ∀ m : ℕ, B < m →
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
                i.elim 1 (fun j => (orbitTuple g hg m j : K)))) + C

set_option maxHeartbeats 2600000 in
theorem effective_patch_prime_cut :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l H : ℕ)
        (w : List FieldCode.Code × ℕ) (P C B : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
        (_ : ∀ i, p i ≠ 0) (_ : 0 < H) (_ : PatchRate a rel g p l w)
        (_ : 0 < P) (_ : H ∣ P) (L : Type) [Field L] [NumberField L] (e : K ≃+* L)
        (_ : PatchGraphTail e g hg p l w.2 P C B),
      FIND R : ℕ, TorusPrimeCut g hg p H R) := by
  eff_intro' α K a rel g n p l H w P C B hgen ha hr hg hind hp hH hw hP hdiv L e htail
  obtain ⟨⟨xs,hps,hx⟩,hd,_⟩ := hw
  obtain ⟨d,hd',_,hcut⟩ := patch_prime_cut hgen ha hr hps e g hg hind p hp
    (fun i => hx.1 i (Finset.mem_univ i)) hx.2.1
    (fun i u => hx.2.2.1 i (Finset.mem_univ i) u.val u.property) hx.2.2.2
    l (timeBudget p) H hH (timeBudget_correct p)
  have he : d = w.2 := Part.some_inj.mp (hd'.symm.trans hd)
  subst d
  obtain ⟨N,hN,hisol⟩ := hcut P hP hdiv C
  eff_have : getE (timeBudget p)
  · eff_apply effective_timeBudget α K n p <;> eff
  eff_obtain R hR := can_graph_cut (((rel,w.1),P),l,timeBudget p,C) ⟨N,hN⟩
  · eff
  eff_use max B R
  · eff
  have heq : R = N := Part.some_inj.mp (hR.symm.trans hN)
  subst R
  obtain ⟨X,π,A,D,first,second,k,r,us,vs,hb,hc,hgraph⟩ := htail
  exact hisol X π A D first second k r us vs hb hc B hgraph

end Q474.Counter
