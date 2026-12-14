import Q476.CurveReduction

/-! Proper closed subsets of an integral Noetherian curve, including its scheme
points, and the generic-point test used in the residue solver. -/

namespace Q476.CurveNormalization

open TopologicalSpace

section Dimension

variable {C : Type*} [TopologicalSpace C] [T0Space C] [IrreducibleSpace C]

/-- In dimension at most one, a proper irreducible closed subset is minimal.
Each of its points is therefore generic for it, and uniqueness uses only T₀. -/
theorem subsingleton_of_irreducible_proper
    (dim : topologicalKrullDim C ≤ 1) {T : Set C}
    (closed : IsClosed T) (irred : IsIrreducible T) (proper : T ≠ Set.univ) :
    T.Subsingleton := by
  let component : IrreducibleCloseds C := ⟨T, irred, closed⟩
  have minimal : IsMin component := by
    rcases Order.krullDim_le_one_iff.mp dim component with h | h
    · exact h
    · have upper : component ≤
          ⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩ :=
        Set.subset_univ T
      exact (proper (Set.Subset.antisymm (Set.subset_univ T) (h upper))).elim
  have generic : ∀ z ∈ T, IsGenericPoint z T := by
    intro z hz
    have below :
        (⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          IrreducibleCloseds C) ≤ component :=
      closure_minimal (Set.singleton_subset_iff.mpr hz) closed
    exact Set.Subset.antisymm below (minimal below)
  intro z hz w hw
  exact (generic z hz).eq (generic w hw)

/-- The Noetherian decomposition is finite even when the pullback is empty. -/
theorem finite_of_proper_closed [NoetherianSpace C]
    (dim : topologicalKrullDim C ≤ 1) {T : Set C}
    (closed : IsClosed T) (proper : T ≠ Set.univ) : T.Finite := by
  obtain ⟨pieces, finite, closedPiece, irred, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible closed
  apply finite.sUnion
  intro Z hZ
  apply Set.Subsingleton.finite
  apply subsingleton_of_irreducible_proper dim (closedPiece Z hZ) (irred Z hZ)
  intro whole
  have sub : Z ⊆ ⋃₀ pieces := fun _ hz => ⟨Z, hZ, hz⟩
  rw [whole] at sub
  exact proper (Set.Subset.antisymm (Set.subset_univ _) sub)

end Dimension

open AlgebraicGeometry CategoryTheory Q476.Algo

/-- For a morphism from the normalization, testing the generic point suffices
to decide whether the pullback of a closed target is the whole curve. -/
theorem all_of_generic {C S : Scheme} [AlgebraicGeometry.IsIntegral C]
    (f : C ⟶ S) {V : Set S} (closed : IsClosed V)
    (passes : f (genericPoint C) ∈ V) (z : C) : f z ∈ V :=
  ((genericPoint_spec C).mem_closed_set_iff (closed.preimage f.continuous)).mp
    passes (Set.mem_univ z)

theorem finite_of_not_generic {C S : Scheme} [AlgebraicGeometry.IsIntegral C]
    [AlgebraicGeometry.IsNoetherian C] (dim : topologicalKrullDim C ≤ 1)
    (f : C ⟶ S) {V : Set S} (closed : IsClosed V)
    (misses : f (genericPoint C) ∉ V) : (f ⁻¹' V).Finite := by
  apply finite_of_proper_closed dim (closed.preimage f.continuous)
  intro whole
  apply misses
  change genericPoint C ∈ f ⁻¹' V
  rw [whole]
  exact Set.mem_univ _

/-- The orbit may use a smaller point type, for instance points rational over
a fixed field embedded into the points of the geometric normalization.
Computational inputs include a decision procedure at the generic point and
a solver for finite pullbacks. The geometric arguments supply both proofs
required by the whole-curve test. -/
def ofNormalization {X Y : Type*} {x : ℕ → X} {hit : X → Bool} {i j : ℕ}
    {g : X → Option X} {u : Y → Y} {π : ℕ → Y → X} {Q : Y}
    (projection : CurveLift.ProjectionData g u π j)
    (orbit : ∀ n, g (x n) = some (x (n + 1))) (start : π 0 Q = x i)
    {C S : Scheme} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsNoetherian C]
    (dim : topologicalKrullDim C ≤ 1) (points : Y ↪ C) (maps : ℕ → (C ⟶ S))
    (V : Set S) (closed : IsClosed V)
    (compatible : ∀ r < j, ∀ z, hit (π r z) = true ↔ maps r (points z) ∈ V)
    (genericTest : ∀ r, Decidable (maps r (genericPoint C) ∈ V))
    (solveFinite : ∀ r < j, Set.Finite {z | hit (π r z) = true} →
      {a : List (ℕ × ℕ) // ∀ m, Covers a m ↔ hit (π r (u^[m] Q)) = true}) :
    CurveReduction.Data x hit i j where
  Y := Y
  g := g
  u := u
  π := π
  Q := Q
  projection := projection
  orbit := orbit
  start := start
  whole := fun r => @decide _ (genericTest r)
  allHit := by
    intro r hr passes z
    let _ : Decidable (maps r (genericPoint C) ∈ V) := genericTest r
    exact (compatible r hr z).mpr
      (all_of_generic (maps r) closed (of_decide_eq_true passes) (points z))
  proper := by
    intro r hr fails
    let _ : Decidable (maps r (genericPoint C) ∈ V) := genericTest r
    have misses : maps r (genericPoint C) ∉ V := fun h => fails (decide_eq_true h)
    have finite := finite_of_not_generic dim (maps r) closed misses
    exact (finite.preimage_embedding points).subset fun z hz => (compatible r hr z).mp hz
  solveFinite := solveFinite

end Q476.CurveNormalization
