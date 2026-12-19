import Q478.HodgeGlue
import Q478.HodgeHiggs

namespace Q478.Hodge

variable {G E K D X Y R : Type*} [Group G] [Field K] [AddCommGroup E]
    [Module K E] [DistribMulAction G E] [SMulCommClass G K E]
    [MulAction G D]

/-- The constant vector space attached to a chart. -/
def centralSpace (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    [DistribMulAction G E] [SMulCommClass G K E] (H : Set G) :
    Submodule K (E →ₗ[K] E) where
  carrier := {T | commutesWith H T}
  zero_mem' := by
    intro h _ x
    simp
  add_mem' := by
    intro S T hS hT h hh x
    simp only [LinearMap.add_apply, hS h hh x, hT h hh x, smul_add]
  smul_mem' := by
    intro c T hT h hh x
    simp only [LinearMap.smul_apply, hT h hh x, smul_comm h c]

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R] [Nonempty R]
    {f : X → D} {t : Y → D} {p : R → X} {q : R → Y}

/-- A single linear equivalence works on the entire connected arrow chart. -/
theorem linear_chart_change [Countable G] [BaireSpace R]
    [TopologicalSpace D] [T2Space D]
    (hf : chartContinuation G f) (ht : chartContinuation G t)
    (hp : IsOpenMap p) (hq : IsOpenMap q)
    (hs : ∀ g : G, Continuous (fun r => g • f (p r)))
    (he : Continuous (fun r => t (q r)))
    (orbit : ∀ r, ∃ g : G, g • f (p r) = t (q r))
    (extend : ∀ (g : G) (U : Set R), IsOpen U → U.Nonempty →
      Set.EqOn (fun r => g • f (p r)) (fun r => t (q r)) U →
      (fun r => g • f (p r)) = (fun r => t (q r))) :
    ∃ (g : G) (e : centralSpace K E (chartFixers G f) ≃ₗ[K]
        centralSpace K E (chartFixers G t)),
      (∀ r, g • f (p r) = t (q r)) ∧
      ∀ b : G, (∀ r, b • f (p r) = t (q r)) →
        ∀ T, (e T).val = conjugateLinear b T.val := by
  obtain ⟨g, hg⟩ := exists_global_change
    (source := fun g : G => fun r => g • f (p r))
    (target := fun r => t (q r)) hs he orbit extend
  have h := chartFixers_conjugate hf ht hp hq (g := g) (congrFun hg)
  have back : ∀ k ∈ chartFixers G f, g * k * g⁻¹ ∈ chartFixers G t := by
    intro k hk
    apply (h _).mp
    rw [mul_assoc g⁻¹ _ g, mul_assoc (g * k), inv_mul_cancel, mul_one, inv_mul_cancel_left]
    exact hk
  refine ⟨g, {
    toEquiv := linearCentralTransport (R := K) (V := E) g
      (fun k hk => (h k).mpr hk) back
    map_add' := ?_
    map_smul' := ?_ }, congrFun hg, ?_⟩
  · intro S T
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • (S.val (g⁻¹ • x) + T.val (g⁻¹ • x)) =
      g • S.val (g⁻¹ • x) + g • T.val (g⁻¹ • x)
    exact smul_add _ _ _
  · intro c T
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • (c • T.val (g⁻¹ • x)) = c • (g • T.val (g⁻¹ • x))
    exact smul_comm _ _ _
  · intro b hb T
    apply LinearMap.ext
    intro x
    have hT : commutesWith (chartFixers G f) T.val := T.property
    exact congrFun (conjugateMap_eq (change_ratio_fixes hf hp
      (fun r => (congrFun hg r).trans (hb r).symm)) hT) x

/-- The equality holds on all endomorphisms in the source centralizer even
when composable-pair charts project onto a proper open subset. -/
theorem linear_chart_cocycle (hf : chartContinuation G f) (hp : IsOpenMap p)
    {a b c : G} (h : ∀ r, b • (a • f (p r)) = c • f (p r))
    (T : centralSpace K E (chartFixers G f)) :
    conjugateLinear b (conjugateLinear a T.val) = conjugateLinear c T.val := by
  apply LinearMap.ext
  intro x
  have hT : commutesWith (chartFixers G f) T.val := T.property
  exact congrFun (conjugate_chart_cocycle hf hp h hT) x

/-- On complexified fibres the change of lift respects every degree of
the induced endomorphism grading. -/
theorem preserve_end_degree (A B : HodgeGrading K E) (g : G)
    (pieces : ∀ i x, x ∈ A.piece i ↔ g • x ∈ B.piece i)
    (d : ℤ) (T : E →ₗ[K] E)
    (degree : ∀ i x, x ∈ A.piece i → T x ∈ A.piece (i + d)) :
    ∀ i x, x ∈ B.piece i → conjugateLinear g T x ∈ B.piece (i + d) := by
  intro i x hx
  apply (pieces (i + d) (T (g⁻¹ • x))).mp
  apply degree
  apply (pieces i _).mpr
  rwa [smul_inv_smul]

end Q478.Hodge


