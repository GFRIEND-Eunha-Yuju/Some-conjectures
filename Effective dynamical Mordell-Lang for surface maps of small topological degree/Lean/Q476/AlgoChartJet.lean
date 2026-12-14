import Q476.AlgoJet
import Q476.AlgoChartTest

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra K L] {d : ℕ}

/-- Multiply an approximation by 1 - c*u, gaining one order at every step. -/
theorem divide_mod_power (I p : Ideal R) (x u c : R)
    (hu : u * x ∈ I) (hc : 1 - c * u ∈ p) (N : ℕ) :
    x ∈ I ⊔ p ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp ih
    rw [pow_succ]
    refine Submodule.mem_sup.mpr ⟨(1 - c * u) * a + c * (u * x),
      I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hu), b * (1 - c * u),
      Ideal.mul_mem_mul hb hc, ?_⟩
    rw [← eq]
    ring

variable (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

noncomputable def equationIdeal : Ideal (MvPolynomial (Fin d) K) :=
  Ideal.span (PolyExpr.toMv '' {q | q ∈ E})

theorem quotient_multiple (π : MvPolynomial (Fin d) K →+* R)
    (surj : Function.Surjective π) (ker : RingHom.ker π = equationIdeal E)
    (j i : Fin d) (u : MvPolynomial (Fin d) K)
    (div : π u * classes π F i ∈ Ideal.span {classes π F j}) :
    u * (F i).toMv ∈ Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp div
  obtain ⟨v, rfl⟩ := surj z
  have diff : u * (F i).toMv - (F j).toMv * v ∈ equationIdeal E := by
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact hz
  let I := Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E}))
  have incl : equationIdeal E ≤ I :=
    Ideal.span_le.mpr fun _ h => Ideal.subset_span (Set.mem_insert_of_mem _ h)
  have prod : (F j).toMv * v ∈ I :=
    I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
  exact (sub_add_cancel _ _ : u * (F i).toMv - (F j).toMv * v + (F j).toMv * v =
    u * (F i).toMv) ▸ I.add_mem (incl diff) prod

theorem jet_of_denominator (N : ℕ) (x : Fin d → L) (j : Fin d)
    (u : MvPolynomial (Fin d) K) (hu : aeval x u ≠ 0)
    (div : ∀ i, u * (F i).toMv ∈
      Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E}))) :
    Jet E F N x j := by
  let I := Ideal.span (Set.range fun k : Fin (F j :: E).length =>
    MvPolynomial.map (algebraMap K L) ((F j :: E).get k).toMv)
  have incl : Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) ≤
      Ideal.comap (MvPolynomial.map (algebraMap K L)) I := by
    apply Ideal.span_le.mpr
    have member (q : PolyExpr (Fin d) K) (hq : q ∈ F j :: E) :
        q.toMv ∈ Ideal.comap (MvPolynomial.map (algebraMap K L)) I := by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hq
      exact Ideal.subset_span ⟨k, rfl⟩
    intro P hP
    rcases Set.mem_insert_iff.mp hP with rfl | ⟨q, hq, rfl⟩
    · exact member _ List.mem_cons_self
    · exact member _ (List.mem_cons_of_mem _ hq)
  have evaluate : ∀ P : MvPolynomial (Fin d) K,
      eval x (MvPolynomial.map (algebraMap K L) P) = aeval x P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp [ha]
  intro i
  refine divide_mod_power I _ _ (MvPolynomial.map (algebraMap K L) u)
    (C (aeval x u)⁻¹) ?_ ?_ N
  · rw [← map_mul]
    exact incl (div i)
  · rw [RingHom.mem_ker, map_sub, map_one, map_mul, eval_C, evaluate, inv_mul_cancel₀ hu,
      sub_self]

theorem jet_of_regular (π : MvPolynomial (Fin d) K →+* R)
    (surj : Function.Surjective π) (ker : RingHom.ker π = equationIdeal E)
    (N : ℕ) (x : Fin d → L) (v : R →+* L)
    (factor : ∀ P, v (π P) = aeval x P)
    (regular : RegularAt (classes π F) (RingHom.ker v)) :
    ∃ j, Jet E F N x j := by
  obtain ⟨j, z, hz, div⟩ := regular
  obtain ⟨u, rfl⟩ := surj z
  refine ⟨j, jet_of_denominator E F N x j u ?_ (fun i =>
    quotient_multiple E F π surj ker j i u (div i))⟩
  rw [← factor]
  exact hz

end Q476.Algo.LocalCharts
