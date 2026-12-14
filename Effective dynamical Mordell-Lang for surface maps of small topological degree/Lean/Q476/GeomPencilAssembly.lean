import Mathlib
import Q476.GeomPencilMonic
import Q476.GeomPencilFrac
import Q476.GeomPencilMinimal
import Q476.GeomPencilBound
import Q476.GeomPencilSpace
import Q476.GeomPencilTransfer

/-!
# A separating equation bounded by the Hilbert slope of a projective curve

On the affine cone the two linear forms with no simultaneous projective
zero define a finite projection. The minimal equation for a third form
has positive degree bounded by the slope of the Hilbert function. Taking
its homogeneous component of that degree separates the specified point.
-/

namespace Q476.GeomPencilAssembly

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

/-- Bound the degree before pulling the equation back from the fraction field. -/
theorem bounded_relation (V : ℕ → Submodule K E) [∀ n, FiniteDimensional K (V n)]
    (a b c : E) (hx : AlgebraicIndependent K ![b, c])
    (ha : IsIntegral (Algebra.adjoin K {b, c}) a)
    (mem : ∀ i j k : ℕ, a ^ i * b ^ j * c ^ k ∈ V (i + j + k))
    (D e : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = D * n + e) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ D ∧ ∃ P : Fin r → MvPolynomial (Fin 2) K,
      a ^ r + ∑ i : Fin r, aeval ![b, c] (P i) * a ^ i.val = 0 := by
  have hrange : Set.range (![b, c] : Fin 2 → E) = {b, c} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hy
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩
  rw [← hrange] at ha
  obtain ⟨P, rel, hind⟩ := GeomPencilMinimal.pencil_relation hx ha rfl
  have hpos := minpoly.natDegree_pos ha
  rw [GeomPencilMinimal.minpoly_degree hx ha] at hpos
  exact ⟨_, hpos,
    GeomPencilBound.degree_le V a ![b, c] _ hx hind mem D e hilbert, P, rel⟩

variable [Finite σ] [IsAlgClosed K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous separator for a point outside the cone, using a pencil
through that point and the Hilbert function of the quotient itself. -/
theorem separator (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (htr : Algebra.trdeg K (MvPolynomial σ K ⧸ I) = 2) (p : σ → K)
    (a b c : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (hpa : eval p a ≠ 0) (hpb : eval p b = 0) (hpc : eval p c = 0)
    (hzero : zeroLocus K (I ⊔ Ideal.span {b, c}) ⊆ {0})
    (D e : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (GeomPencilSpace.piece I n) : ℝ) = D * n + e) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ D ∧ ∃ F : MvPolynomial σ K,
      F.IsHomogeneous r ∧ eval p F ≠ 0 ∧ ∀ q ∈ zeroLocus K I, eval q F = 0 := by
  have hint := GeomPencilMonic.all_integral_of_zeroLocus I b c
    (fun _ h n => homogeneousComponent_mem_of_mem hI h n) hb hc hzero
  obtain ⟨hx, hint'⟩ := GeomPencilFrac.fraction_pair
    (E := FractionRing (MvPolynomial σ K ⧸ I))
    (Ideal.Quotient.mk I b) (Ideal.Quotient.mk I c) htr hint
  obtain ⟨N, hN⟩ := hilbert
  obtain ⟨r, hr, hD, P, rel⟩ := bounded_relation (GeomPencilSpace.fieldPiece I)
    (GeomPencilSpace.image I a) (GeomPencilSpace.image I b) (GeomPencilSpace.image I c)
    hx (hint' (Ideal.Quotient.mk I a)) (GeomPencilSpace.mem I a b c ha hb hc) D e
    ⟨N, fun n hn => by rw [GeomPencilSpace.fieldPiece_finrank, hN n hn]⟩
  refine ⟨r, hr, hD, ?_⟩
  exact GeomPencilTransfer.quotient_separator I hI p a b c ha hb hc hpa hpb hpc
    (IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ I) (FractionRing (MvPolynomial σ K ⧸ I)))
    (IsFractionRing.injective (MvPolynomial σ K ⧸ I)
      (FractionRing (MvPolynomial σ K ⧸ I))) P rel

/-- When the slope is a natural number, every separator can be raised
to that common degree without changing its vanishing on the cone. -/
theorem separator_exact (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (htr : Algebra.trdeg K (MvPolynomial σ K ⧸ I) = 2) (p : σ → K)
    (a b c : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (hpa : eval p a ≠ 0) (hpb : eval p b = 0) (hpc : eval p c = 0)
    (hzero : zeroLocus K (I ⊔ Ideal.span {b, c}) ⊆ {0})
    (D : ℕ) (e : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (GeomPencilSpace.piece I n) : ℝ) = (D : ℝ) * n + e) :
    ∃ F : MvPolynomial σ K, F.IsHomogeneous D ∧ eval p F ≠ 0 ∧
      ∀ q ∈ zeroLocus K I, eval q F = 0 := by
  obtain ⟨r, _, hr, F, hF, hp, hvan⟩ :=
    separator I hI htr p a b c ha hb hc hpa hpb hpc hzero D e hilbert
  have hle : r ≤ D := by exact_mod_cast hr
  have hpow (n : ℕ) : (a ^ n).IsHomogeneous n := by
    induction n with
    | zero => rw [pow_zero]; exact isHomogeneous_one σ K
    | succ n ih => rw [pow_succ]; exact ih.mul ha
  refine ⟨F * a ^ (D - r), ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hle] using hF.mul (hpow (D - r))
  · rw [map_mul, map_pow]
    exact mul_ne_zero hp (pow_ne_zero _ hpa)
  · intro q hq
    rw [map_mul, hvan q hq, zero_mul]

end Q476.GeomPencilAssembly
