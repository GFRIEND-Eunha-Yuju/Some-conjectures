import Q476.AlgoLoci

/-!
# Local homogeneous representatives for legal iterates

Choose a chart at the first step, then pull an open neighbourhood of the
remaining orbit back along that step. Substituting the chart into a tuple
of common degree allows the normalization scalar to be factored out.
-/

namespace Q476.GeomIteratedAtlas

open Q476.Algo MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
  {charts : List (Fin d → PolyExpr (Fin d) K)}
  {components : Fin s → DNF (Fin d) K}

theorem chart_scale (g : ProjectiveLoci charts components)
    (chart : Fin d → PolyExpr (Fin d) K) (hc : chart ∈ charts)
    (q : NormalPoint K d) (hq : q ∈ g.surface) (hn : q ∈ chartDomain chart) :
    ∃ u : K, u ≠ 0 ∧ (definedValue charts q).val = u • chartValue chart q.val := by
  let v : {w : Fin d → K // w ≠ 0} := ⟨chartValue chart q.val, hn⟩
  have eq : definedValue charts q = decode v :=
    ((projectiveStep_graph charts q _).mp (g.agree chart hc q hq hn)).2
  refine ⟨(v.val (pivot v))⁻¹, inv_ne_zero (pivot_ne_zero v), ?_⟩
  rw [eq]
  funext j
  change v.val j / v.val (pivot v) = (v.val (pivot v))⁻¹ * v.val j
  rw [div_eq_mul_inv, mul_comm]

/-- The ambient open set is chosen so that every surface point in it
admits the entire iterate and is represented by the same polynomial tuple. -/
theorem local_representation (g : ProjectiveLoci charts components)
    (n : ℕ) (p : NormalPoint K d)
    (hp : p ∈ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) n) :
    ∃ U : Set (NormalPoint K d), IsOpen U ∧ p ∈ U ∧
      U ∩ g.surface ⊆ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) n ∧
      ∃ m : ℕ, ∃ F : Fin d → MvPolynomial (Fin d) K,
        (∀ j, (F j).IsHomogeneous m) ∧
        ∀ q ∈ U ∩ g.surface, ∃ t : K, t ≠ 0 ∧
          ((definedValue charts)^[n] q).val = t • (fun j => eval q.val (F j)) := by
  induction n generalizing p with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ h => h.2,
      1, X, isHomogeneous_X K, ?_⟩
    intro q _
    refine ⟨1, one_ne_zero, ?_⟩
    funext j
    simp
  | succ n ih =>
    rw [iteratedDomain] at hp
    obtain ⟨V, hV, hpV, hdom, m, F, hF, hrep⟩ := ih (definedValue charts p) hp.2
    obtain ⟨chart, hc, hn⟩ := hp.1.2
    obtain ⟨k, hk⟩ := g.homogeneous chart hc
    obtain ⟨W, hW, hpre⟩ := continuousOn_iff'.mp g.continuous V hV
    have hpW : p ∈ W := by
      have h : p ∈ W ∩ (g.surface ∩ atlasDomain charts) := by
        rw [← hpre]
        exact ⟨hpV, hp.1⟩
      exact h.1
    have legal (q : NormalPoint K d) (hq : q ∈ (chartDomain chart ∩ W) ∩ g.surface) :
        q ∈ g.surface ∩ atlasDomain charts ∧ definedValue charts q ∈ V ∩ g.surface := by
      have hqD : q ∈ g.surface ∩ atlasDomain charts := ⟨hq.2, chart, hc, hq.1.1⟩
      have h : q ∈ definedValue charts ⁻¹' V ∩ (g.surface ∩ atlasDomain charts) := by
        rw [hpre]
        exact ⟨hq.1.2, hqD⟩
      exact ⟨hqD, h.1, g.maps hqD⟩
    choose G hG hsub using fun j => chart_substitute chart hk (hF j)
    refine ⟨chartDomain chart ∩ W, (isOpen_chartDomain chart ⟨k, hk⟩).inter hW,
      ⟨hn, hpW⟩, ?_, k * m, G, hG, ?_⟩
    · intro q hq
      rw [iteratedDomain]
      exact ⟨(legal q hq).1, hdom (legal q hq).2⟩
    · intro q hq
      obtain ⟨t, ht, heq⟩ := hrep _ (legal q hq).2
      obtain ⟨u, hu, huq⟩ := chart_scale g chart hc q hq.2 hq.1.1
      refine ⟨t * u ^ m, mul_ne_zero ht (pow_ne_zero _ hu), ?_⟩
      rw [Function.iterate_succ_apply, heq, huq]
      funext j
      change t * eval (u • chartValue chart q.val) (F j) =
        t * u ^ m * eval q.val (G j)
      rw [(hF j).eval_smul, hsub j, mul_assoc]

end Q476.GeomIteratedAtlas
