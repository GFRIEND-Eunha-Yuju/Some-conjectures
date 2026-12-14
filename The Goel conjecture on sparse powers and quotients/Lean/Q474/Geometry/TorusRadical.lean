import Q474.Geometry.TorusPresentation
import Q474.Geometry.IdealDescent

/-! Radical tests on a stratum use the input equations together with every
inverse-variable relation. No decomposition into prime ideals is needed. -/

namespace Q474.Geometry

variable {K α : Type*} [Field K] [Fintype α]

theorem torus_node_preimage (s : List (MvPolynomial (Bool × α) K))
    (a : List α) (ha : ∀ i, i ∈ a) :
    Ideal.comap (torusPresentation K α) (nodeRadical (torusPresentation K α) s) =
      (Ideal.span {x | x ∈ s ++ a.map (torusRelation K)}).radical := by
  have he : {x | x ∈ s ++ a.map (torusRelation K)} =
      {x | x ∈ s} ∪ Set.range (torusRelation (α := α) K) := by
    ext x
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, Set.mem_union,
      Set.mem_range, ha, true_and]
  rw [nodeRadical, Ideal.comap_radical, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ (torusPresentation_surjective K α),
    ← RingHom.ker_eq_comap_bot, torusPresentation_kernel, he, Ideal.span_union]

theorem torus_node_mem (s : List (MvPolynomial (Bool × α) K))
    (a : List α) (ha : ∀ i, i ∈ a) (P : MvPolynomial (Bool × α) K) :
    torusPresentation K α P ∈ nodeRadical (torusPresentation K α) s ↔
      P ∈ (Ideal.span {x | x ∈ s ++ a.map (torusRelation K)}).radical := by
  rw [← torus_node_preimage s a ha, Ideal.mem_comap]

theorem torus_node_empty (s : List (MvPolynomial (Bool × α) K))
    (a : List α) (ha : ∀ i, i ∈ a) :
    nodeRadical (torusPresentation K α) s = ⊤ ↔
      (1 : MvPolynomial (Bool × α) K) ∈ Ideal.span {x | x ∈ s ++ a.map (torusRelation K)} := by
  simpa only [map_one, ← Ideal.eq_top_iff_one, Ideal.radical_eq_top] using
    torus_node_mem s a ha 1

theorem torus_node_split (s : List (MvPolynomial (Bool × α) K))
    (a : List α) (ha : ∀ i, i ∈ a) (P Q : MvPolynomial (Bool × α) K) :
    (torusPresentation K α P ∉ nodeRadical (torusPresentation K α) s ∧
      torusPresentation K α Q ∉ nodeRadical (torusPresentation K α) s ∧
      torusPresentation K α P * torusPresentation K α Q ∈ nodeRadical (torusPresentation K α) s) ↔
    (P ∉ (Ideal.span {x | x ∈ s ++ a.map (torusRelation K)}).radical ∧
      Q ∉ (Ideal.span {x | x ∈ s ++ a.map (torusRelation K)}).radical ∧
      P * Q ∈ (Ideal.span {x | x ∈ s ++ a.map (torusRelation K)}).radical) := by
  rw [← map_mul, torus_node_mem s a ha, torus_node_mem s a ha, torus_node_mem s a ha]

end Q474.Geometry
