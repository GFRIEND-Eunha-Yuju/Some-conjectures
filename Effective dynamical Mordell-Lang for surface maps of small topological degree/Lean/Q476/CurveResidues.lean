import Mathlib
import Q476.AlgoOutput
import Q476.AlgoResidue
import Q476.CurveLift

/-! Q476, §7. Assemble the return times on a periodic curve. -/

namespace Q476.CurveResidues

open Q476.Algo Q476.CurveLift

variable {X Y : Type*}

/-- The finite-target solver is evaluated only for a proper inverse image. -/
def chooseAnswer (whole : Bool) (solveFinite : Unit → List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  if whole = true then allTimes else solveFinite ()

theorem chooseAnswer_correct (u : Y → Y) (Q : Y) (target : Set Y)
    (whole : Bool) (solveFinite : Unit → List (ℕ × ℕ))
    (test : whole = true ↔ target = Set.univ)
    (casesTarget : target = Set.univ ∨ target.Finite)
    (correct : target.Finite → ∀ n : ℕ,
      Covers (solveFinite ()) n ↔ (u^[n]) Q ∈ target) (n : ℕ) :
    Covers (chooseAnswer whole solveFinite) n ↔ (u^[n]) Q ∈ target := by
  by_cases hall : whole = true
  · rw [chooseAnswer, if_pos hall, test.mp hall]
    exact iff_of_true (covers_allTimes n) (Set.mem_univ _)
  · rw [chooseAnswer, if_neg hall]
    exact correct (casesTarget.resolve_left (fun h => hall (test.mpr h))) n

variable {g : X → Option X} {u : Y → Y} {π : ℕ → Y → X}
  {x : ℕ → X} {Q : Y} {i j : ℕ}

/-- Translate a solution on the normalization to the index convention of
`mergeResidues`.  No injectivity at the branches above a singularity is used. -/
theorem residue_correct (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    (V : Set X) (hit : ℕ → Bool) (hhit : ∀ n, hit n = true ↔ x n ∈ V)
    (answers : ℕ → List (ℕ × ℕ))
    (correct : ∀ r < j, ∀ m : ℕ, Covers (answers r) m ↔ (u^[m]) Q ∈ π r ⁻¹' V)
    (r : ℕ) (hr : r < j) (m : ℕ) :
    Covers (answers r) m ↔ hit (i + r + j * m) = true := by
  rw [hhit, Nat.add_right_comm i r (j * m), projection.hit_iff hx hQ m hr.le V]
  exact correct r hr m

/-- The prefix excludes the first point on the periodic curve. The first
residue contains that point, even for period one and a zero-length prefix. -/
theorem assemble_correct (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    (V : Set X) (hit : ℕ → Bool) (hhit : ∀ n, hit n = true ↔ x n ∈ V)
    (answers : ℕ → List (ℕ × ℕ))
    (correct : ∀ r < j, ∀ m : ℕ, Covers (answers r) m ↔ (u^[m]) Q ∈ π r ⁻¹' V)
    (n : ℕ) :
    Covers (hitPrefix hit i ++ mergeResidues i j answers) n ↔ x n ∈ V := by
  have tail : Covers (mergeResidues i j answers) n ↔ i ≤ n ∧ hit n = true :=
    mergeResidues_correct i j answers hit projection.positive
      (residue_correct projection hx hQ V hit hhit answers correct) n
  rw [covers_append, covers_hitPrefix, tail, hhit]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2
  · intro h
    rcases lt_or_ge n i with hlt | hge
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hge, h⟩

/-- For a closed surface target, it suffices to solve finite pullbacks.
The other residues use the progression of all nonnegative integers. -/
theorem closed_target_correct [TopologicalSpace X] [TopologicalSpace Y]
    (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    (V : Set X) (closedV : IsClosed V) (continuous : ∀ r < j, Continuous (π r))
    (proper_finite : ∀ T : Set Y, IsClosed T → T ≠ Set.univ → T.Finite)
    (hit whole : ℕ → Bool) (hhit : ∀ n, hit n = true ↔ x n ∈ V)
    (test : ∀ r < j, whole r = true ↔ π r ⁻¹' V = Set.univ)
    (solveFinite : ℕ → List (ℕ × ℕ))
    (correct : ∀ r < j, (π r ⁻¹' V).Finite → ∀ m : ℕ,
      Covers (solveFinite r) m ↔ (u^[m]) Q ∈ π r ⁻¹' V)
    (n : ℕ) :
    Covers (hitPrefix hit i ++ mergeResidues i j
      (fun r => chooseAnswer (whole r) (fun _ => solveFinite r))) n ↔ x n ∈ V := by
  refine assemble_correct projection hx hQ V hit hhit _ ?_ n
  intro r hr m
  refine chooseAnswer_correct u Q (π r ⁻¹' V) (whole r) (fun _ => solveFinite r)
    (test r hr) ?_ (correct r hr) m
  by_cases hall : π r ⁻¹' V = Set.univ
  · exact Or.inl hall
  · exact Or.inr (proper_finite _ (closedV.preimage (continuous r hr)) hall)

/-- Applied to the finite automorphism group of a curve of genus at least
two. Finiteness and closure under right composition by the given map suffice. -/
theorem repeat_of_finite_maps (u : Y → Y) (Q : Y) (family : Set (Y → Y))
    (finite : family.Finite) (identity : id ∈ family)
    (step : ∀ f ∈ family, f ∘ u ∈ family) :
    ∃ a b : ℕ, a < b ∧ (u^[a]) Q = (u^[b]) Q := by
  have powers : ∀ n : ℕ, (u^[n]) ∈ family := by
    intro n
    induction n with
    | zero => exact identity
    | succ n ih => exact step (u^[n]) ih
  by_contra h
  have injective : Function.Injective (fun n : ℕ => u^[n]) := by
    intro a b heq
    rcases lt_trichotomy a b with hab | hab | hab
    · exact False.elim (h ⟨a, b, hab, congrFun heq Q⟩)
    · exact hab
    · exact False.elim (h ⟨b, a, hab, congrFun heq.symm Q⟩)
  apply Set.infinite_range_of_injective injective
  apply finite.subset
  rintro _ ⟨n, rfl⟩
  exact powers n

end Q476.CurveResidues
