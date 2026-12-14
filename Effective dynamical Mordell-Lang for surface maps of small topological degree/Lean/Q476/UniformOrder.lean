import Q476.AlgoJet
import Q476.GeomKrull
import Q476.AlgoChartDescent
import Q476.LimitField

namespace Q476.Algo.LocalCharts
open MvPolynomial Filter

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

theorem jet_mono (x : Fin d → L) (j : Fin d) {a b : ℕ} (h : a ≤ b)
    (hb : Jet E F b x j) : Jet E F a x j := by
  intro i
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (hb i)
  have le : (RingHom.ker (eval x)) ^ b ≤ (RingHom.ker (eval x)) ^ a :=
    Ideal.pow_le_pow_right h
  exact Submodule.mem_sup.mpr ⟨u,hu,v,le hv,he⟩

private theorem allOrders (x : Fin d → L) (j : Fin d) (h : ∀ N, Jet E F N x j) :
    ∃ v : MvPolynomial (Fin d) K, aeval x v ≠ 0 ∧
      ∀ i, v * (F i).toMv ∈ Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) := by
  classical
  let p := RingHom.ker (eval x)
  haveI : p.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun y => ⟨C y, eval_C y⟩)
  let I := Ideal.span (Set.range fun k : Fin (F j :: E).length =>
      MvPolynomial.map (algebraMap K L) ((F j :: E).get k).toMv)
  choose u hu hmul using fun i => GeomKrull.denominator_of_all_orders p I
    (MvPolynomial.map (algebraMap K L) (F i).toMv) (fun n => h n i)
  let v : Fin d → p.primeCompl := fun i => ⟨u i,hu i⟩
  have he : (Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E}))).map
      (MvPolynomial.map (algebraMap K L)) = I := by
    rw [Ideal.map_span]
    unfold I
    congr 1
    have ht : insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E}) =
        PolyExpr.toMv '' {q | q ∈ F j :: E} := by
      rw [show {q | q ∈ F j :: E} = insert (F j) {q | q ∈ E} by ext; simp, Set.image_insert_eq]
    rw [ht, Set.image_image]
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_, List.get_mem _ k, rfl⟩
  obtain ⟨w,hw,hw'⟩ := descend_u (PolyExpr.toMv '' {q | q ∈ E})
    (fun i => (F i).toMv) x j (∏ i, v i).val (∏ i, v i).property (by
      intro i
      rw [he, ← Finset.prod_erase_mul Finset.univ v (Finset.mem_univ i)]
      change (∏ k ∈ Finset.univ.erase i, v k).val * u i * _ ∈ I
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmul i))
  refine ⟨w, ?_, hw'⟩
  rw [eval_map] at hw
  exact hw

theorem uniform_of_transfer
    (transfer : ∀ (x : ℕ → Fin d → L) (j : Fin d) (N : ℕ),
      (∀ᶠ n in atTop, Jet E F N (x n) j) → Jet E F N (LimitField.atLimit x) j) :
    ∃ N : ℕ, ∀ x : Fin d → L, ∀ j, Jet E F N x j →
      ∃ v : MvPolynomial (Fin d) K, aeval x v ≠ 0 ∧
        ∀ i, v * (F i).toMv ∈ Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) := by
  classical
  have each (j : Fin d) : ∃ N : ℕ, ∀ x : Fin d → L, Jet E F N x j →
      ∃ v : MvPolynomial (Fin d) K, aeval x v ≠ 0 ∧
        ∀ i, v * (F i).toMv ∈ Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) := by
    by_contra! bad
    choose x hx fail using bad
    have jet (N : ℕ) : Jet E F N (LimitField.atLimit x) j := by
      apply transfer
      filter_upwards [eventually_ge_atTop N] with n hn
      exact jet_mono E F _ _ hn (hx n)
    obtain ⟨v,hv,hm⟩ := allOrders E F _ j jet
    apply hv
    apply LimitField.zeros
    refine Eventually.of_forall fun n => ?_
    by_contra h
    obtain ⟨i,hi⟩ := fail n v h
    exact hi (hm i)
  choose N hN using each
  refine ⟨Finset.univ.sup N, fun x j h => hN j x ?_⟩
  exact jet_mono E F x j (Finset.le_sup (f := N) (Finset.mem_univ j)) h

end Q476.Algo.LocalCharts

