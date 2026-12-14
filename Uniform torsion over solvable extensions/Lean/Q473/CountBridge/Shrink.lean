import Q473.Height.Counting

namespace Q473.CountBridge

open TopologicalSpace Q473.Height

variable {I S : Type*}

def UniformBoundOn (place : I → S) (points : I → Type*) (Z : Set S) : Prop :=
  ∃ n : ℕ, ∀ i, place i ∈ Z → PointBound (points i) n

/-- The indexing points need neither exhaust nor inject into the topological base. -/
theorem uniformBound_of_shrink [TopologicalSpace S] [NoetherianSpace S]
    (place : I → S) (points : I → Type*)
    (h : ∀ Z : Set S, IsClosed Z → IsIrreducible Z →
      ∃ U : Set S, IsOpen U ∧ (Z ∩ U).Nonempty ∧ UniformBoundOn place points (Z ∩ U)) :
    ∃ n : ℕ, ∀ i, PointBound (points i) n := by
  classical
  have aux (Z : Closeds S) : UniformBoundOn place points (Z : Set S) := by
    apply wellFounded_lt.induction Z
    clear Z
    · intro Z ih
      by_cases hn : (Z : Set S).Nonempty
      · by_cases hi : IsPreirreducible (Z : Set S)
        · obtain ⟨U, ho, ⟨x, hx, hu⟩, a, ha⟩ := h Z Z.isClosed ⟨hn, hi⟩
          let F : Closeds S := ⟨Uᶜ, ho.isClosed_compl⟩
          have hlt : Z ⊓ F < Z := inf_lt_left.mpr fun hh => (hh hx) hu
          obtain ⟨b, hb⟩ := ih _ hlt
          refine ⟨max a b, ?_⟩
          intro i hiZ
          by_cases hiU : place i ∈ U
          · exact (ha i ⟨hiZ, hiU⟩).mono (le_max_left _ _)
          · exact (hb i ⟨hiZ, hiU⟩).mono (le_max_right _ _)
        · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
          obtain ⟨A, B, hA, hB, hc, ha, hb⟩ := hi
          lift A to Closeds S using hA
          lift B to Closeds S using hB
          have hltA : Z ⊓ A < Z := inf_lt_left.mpr (show ¬ Z ≤ A from ha)
          have hltB : Z ⊓ B < Z := inf_lt_left.mpr (show ¬ Z ≤ B from hb)
          obtain ⟨a, h₁⟩ := ih (Z ⊓ A) hltA
          obtain ⟨b, h₂⟩ := ih (Z ⊓ B) hltB
          refine ⟨max a b, ?_⟩
          intro i hiZ
          rcases hc hiZ with H | H
          · exact (h₁ i ⟨hiZ, H⟩).mono (le_max_left _ _)
          · exact (h₂ i ⟨hiZ, H⟩).mono (le_max_right _ _)
      · exact ⟨0, fun i hi => (hn ⟨place i, hi⟩).elim⟩
  obtain ⟨n, hn⟩ := aux ⊤
  exact ⟨n, fun i => hn i (Set.mem_univ _)⟩

/-- Points in a fibre can lie on several components. Choose just one
component for each point to get an upper bound without disjointness. -/
theorem pointBound_of_cover {X C : Type*} {a b : ℕ}
    (pieces : C → Set X) (cover : ∀ x, ∃ c, x ∈ pieces c)
    (number : PointBound C b) (each : ∀ c, PointBound ↥(pieces c) a) :
    PointBound X (b * a) := by
  classical
  choose label hlabel using cover
  apply PointBound.of_fibres label number
  intro c
  apply (each c).of_injective
    (fun x => ⟨x.val, Eq.mp (congrArg (fun d => x.val ∈ pieces d) x.property)
      (hlabel x.val)⟩)
  intro x y hxy
  have hval := congrArg (fun p : ↥(pieces c) => p.val) hxy
  exact Subtype.ext hval

/-- The branch and component types may both vary with the base point. -/
theorem uniformBoundOn_of_branches
    (place : I → S) (points : I → Type*) (Z : Set S)
    (branch : I → Type*) (component : ∀ i, branch i → Type*)
    (pieces : ∀ i, ∀ b : branch i, component i b → Set (points i))
    (cover : ∀ i, place i ∈ Z → ∀ x, ∃ b c, x ∈ pieces i b c)
    {r s n : ℕ}
    (branches : ∀ i, place i ∈ Z → PointBound (branch i) r)
    (components : ∀ i, place i ∈ Z → ∀ b, PointBound (component i b) s)
    (each : ∀ i, place i ∈ Z → ∀ b c, PointBound ↥(pieces i b c) n) :
    ∀ i, place i ∈ Z → PointBound (points i) (r * s * n) := by
  intro i hi
  have total : PointBound (Σ b, component i b) (r * s) := by
    apply PointBound.of_fibres Sigma.fst (branches i hi)
    intro b
    apply (components i hi b).of_surjective
      (fun c => ⟨⟨b, c⟩, rfl⟩)
    rintro ⟨⟨b', c⟩, h⟩
    change b' = b at h
    subst b'
    exact ⟨c, rfl⟩
  refine pointBound_of_cover (fun bc : Σ b, component i b => pieces i bc.1 bc.2)
    ?_ total (fun bc => each i hi bc.1 bc.2)
  intro x
  obtain ⟨b, c, hx⟩ := cover i hi x
  exact ⟨⟨b, c⟩, hx⟩

end Q473.CountBridge
