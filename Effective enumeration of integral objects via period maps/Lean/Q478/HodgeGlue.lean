import Q478.HodgeAtlas
import Q478.HodgeBaire
import Q478.HodgeCentral

namespace Q478.Hodge

variable {G X Y R D E : Type*} [Group G] [MulAction G D] [MulAction G E]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R]
    [Nonempty R]

/-- On one nonempty arrow chart, the transported endomorphism is characterized
by every possible lift change. Analytic continuation is explicit. -/
theorem unique_chart_transport [Countable G] [BaireSpace R]
    [TopologicalSpace D] [T2Space D] {f : X → D} {t : Y → D}
    (hf : chartContinuation G f) (ht : chartContinuation G t)
    {p : R → X} {q : R → Y} (hp : IsOpenMap p) (hq : IsOpenMap q)
    (hs : ∀ g : G, Continuous (fun r => g • f (p r)))
    (he : Continuous (fun r => t (q r)))
    (orbit : ∀ r, ∃ g : G, g • f (p r) = t (q r))
    (extend : ∀ (g : G) (U : Set R), IsOpen U → U.Nonempty →
      Set.EqOn (fun r => g • f (p r)) (fun r => t (q r)) U →
      (fun r => g • f (p r)) = (fun r => t (q r)))
    {T : E → E} (hT : commutesWith (chartFixers G f) T) :
    ∃! S : E → E, commutesWith (chartFixers G t) S ∧
      ∀ g : G, (∀ r, g • f (p r) = t (q r)) → S = conjugateMap g T := by
  obtain ⟨g, h⟩ := exists_global_change
    (source := fun g : G => fun r => g • f (p r))
    (target := fun r => t (q r)) hs he orbit extend
  have hg : ∀ r, g • f (p r) = t (q r) := congrFun h
  refine ⟨conjugateMap g T, ⟨?_, ?_⟩, ?_⟩
  · exact conjugateMap_mem g (fun k hk =>
      (chartFixers_conjugate hf ht hp hq hg k).mpr hk) hT
  · intro b hb
    exact conjugateMap_eq (change_ratio_fixes hf hp
      (fun r => (hg r).trans (hb r).symm)) hT
  · intro S hS
    exact hS.2 g hg

/-- Composition on the centralizer, even if the direct arrow uses a different
lift. The projection here is from the chart of composable pairs. -/
theorem conjugate_chart_cocycle {f : X → D}
    (hf : chartContinuation G f) {p : R → X} (hp : IsOpenMap p)
    {a b c : G} (h : ∀ r, b • (a • f (p r)) = c • f (p r))
    {T : E → E} (hT : commutesWith (chartFixers G f) T) :
    conjugateMap b (conjugateMap a T) = conjugateMap c T := by
  have heq : ∀ r, (b * a) • f (p r) = c • f (p r) := by
    intro r
    rw [mul_smul, h r]
  refine Eq.trans ?_ (conjugateMap_eq (change_ratio_fixes hf hp heq) hT)
  funext x
  simp only [conjugateMap, mul_inv_rev, mul_smul]

/-- On the smooth coarse open, shrink an inertia arrow chart so that
both projections land in one injectivity neighbourhood. -/
theorem inertia_on_centralizer {V : Type*} {f : X → D}
    (hf : chartContinuation G f) {p q : R → X} (hp : IsOpenMap p)
    {π : X → V} {U : Set X} (hinj : Set.InjOn π U)
    (hs : ∀ r, p r ∈ U) (ht : ∀ r, q r ∈ U)
    (hbase : ∀ r, π (p r) = π (q r))
    {g : G} (hg : ∀ r, g • f (p r) = f (q r))
    {T : E → E} (hT : commutesWith (chartFixers G f) T) :
    conjugateMap g T = T := by
  have h : g ∈ chartFixers G f := by
    apply fixes_of_open_projection hf hp
    intro r
    exact (hg r).trans (congrArg f (hinj (hs r) (ht r) (hbase r)).symm)
  funext x
  exact (hT g h (g⁻¹ • x)).symm.trans (congrArg T (smul_inv_smul g x))

end Q478.Hodge
