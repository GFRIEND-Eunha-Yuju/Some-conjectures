import Q476.AlgoChartJet
import Q476.AlgoChartDescentGraded

namespace Q476.Algo.LocalCharts

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L R : Type*} [Field K] [Field L] [Algebra K L] [CommRing R] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

theorem equation_ker :
    RingHom.ker (Ideal.Quotient.mk (equationIdeal E)) = equationIdeal E := by
  ext P
  rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

theorem cone_factor (x : Fin d → L) (hx : ∀ e ∈ E, aeval x e.toMv = 0) :
    ∃ v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* L,
      ∀ P, v (Ideal.Quotient.mk (equationIdeal E) P) = aeval x P := by
  have incl : equationIdeal E ≤ RingHom.ker (aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    exact hx e he
  exact ⟨Ideal.Quotient.lift (equationIdeal E)
    (aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom (fun _ h => incl h), fun _ => rfl⟩

theorem cone_presentation [IsDomain R] (π : MvPolynomial (Fin d) K →+* R)
    (ker : RingHom.ker π = equationIdeal E) : Presentation E π := by
  have locus (x : Fin d → AlgebraicClosure K) :
      x ∈ zeroLocus (AlgebraicClosure K) (equationIdeal E) ↔
        ∀ e ∈ E, aeval x e.toMv = 0 := by
    rw [equationIdeal, zeroLocus_span]
    constructor
    · exact fun h e he => h _ ⟨e, he, rfl⟩
    · rintro h _ ⟨e, he, rfl⟩
      exact h e he
  intro P
  constructor
  · intro hp x hx
    have member : P ∈ equationIdeal E := by rw [← ker, RingHom.mem_ker]; exact hp
    exact mem_zeroLocus_iff.mp ((locus x).mpr hx) P member
  · intro hp
    have rad : P ∈ (equationIdeal E).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K),
        mem_vanishingIdeal_iff]
      exact fun x hx => hp x ((locus x).mp hx)
    obtain ⟨n, hn⟩ := rad
    rw [← ker, RingHom.mem_ker, map_pow] at hn
    exact eq_zero_of_pow_eq_zero hn

theorem regular_of_denominator (π : MvPolynomial (Fin d) K →+* R)
    (ker : RingHom.ker π = equationIdeal E)
    (x : Fin d → L) (v : R →+* L) (factor : ∀ P, v (π P) = aeval x P)
    (j : Fin d) (u : MvPolynomial (Fin d) K) (hu : aeval x u ≠ 0)
    (div : ∀ i, u * (F i).toMv ∈
      Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E}))) :
    RegularAt (classes π F) (RingHom.ker v) := by
  have incl : Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) ≤
      Ideal.comap π (Ideal.span {classes π F j}) := by
    apply Ideal.span_le.mpr
    intro P hP
    rcases Set.mem_insert_iff.mp hP with rfl | hP
    · exact Ideal.subset_span (Set.mem_singleton (classes π F j))
    · have h : P ∈ equationIdeal E := Ideal.subset_span hP
      rw [← ker, RingHom.mem_ker] at h
      change π P ∈ Ideal.span {classes π F j}
      rw [h]
      exact Ideal.zero_mem _
  refine ⟨j, π u, ?_, ?_⟩
  · rw [RingHom.mem_ker, factor]
    exact hu
  · intro i
    have h := incl (div i)
    rw [Ideal.mem_comap, map_mul] at h
    exact h

theorem homogeneous_local [IsDomain R] (π : MvPolynomial (Fin d) K →+* R)
    (surj : Function.Surjective π)
    (graded : (RingHom.ker π).IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (generic : classes π F ≠ 0) {m : ℕ} (degree : ∀ i, (F i).toMv.IsHomogeneous m)
    (p : Ideal R) (regular : RegularAt (classes π F) p) :
    ∃ G : Fin d → MvPolynomial (Fin d) K, (∃ n, ∀ i, (G i).IsHomogeneous n) ∧
      Cross (classes π F) (π ∘ G) ∧ ∃ i, π (G i) ∉ p := by
  obtain ⟨g, cross, j, nonzero⟩ := (regularAt_iff _ generic p).mp regular
  choose G hG using fun i => surj (g i)
  have eq : π ∘ G = g := funext hG
  obtain ⟨n, good, hj⟩ := homogeneous_part_chart π graded (fun i => (F i).toMv)
    G degree (by rw [eq]; exact cross) p j (by rw [hG]; exact nonzero)
  exact ⟨homogeneousComponent n ∘ G,
    ⟨n, fun i => homogeneousComponent_isHomogeneous n (G i)⟩, good, j, hj⟩

end Q476.Algo.LocalCharts
