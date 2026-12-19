import Q478.CoverAssembly
import Q478.CoverIntegral
import Q478.CoverResidue

namespace Q478.Cover

universe u

/-- A finitely generated matrix group admits one finite regular cover
excluding the prescribed bounded words, also after any change of path. -/
theorem linear_boundary_cover {C P : Type*} {G K n : Type u}
    [Group G] [Field K] [Group P] [Fintype n] [DecidableEq n] [Fintype C]
    (M : G →* (Matrix n n K)ˣ) (faithful : Function.Injective M)
    (generators : Set (Matrix n n K)ˣ) (fg : generators.Finite)
    (generated : ∀ g, M g ∈ Subgroup.closure generators)
    (k : C → ℕ) (m : ℕ) (T : (c : C) → Fin (k c) → G) (ρ : P →* G) :
    ∃ q : FiniteImage G,
      (∀ c (a : Fin (k c) → Fin m), boundaryWord (T c) a ≠ 1 →
        ∀ g : G, ∀ x : q.carrier, q.map (g * boundaryWord (T c) a * g⁻¹) * x ≠ x) ∧
      (∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker) := by
  obtain ⟨A, hA, L, _, inverted⟩ := integral_representation M faithful generators fg
    generated _ (boundaryProducts k m T).finite_toSet
    (fun _ hw => boundaryProducts_ne_one k m T hw)
  letI : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨F, fld, fin, ⟨f⟩⟩ := exists_finite_residue A
  obtain ⟨q, avoid, stab⟩ := choose_reduction_quotient k m T f L inverted ρ
  refine ⟨q, ?_, stab⟩
  intro c a ha
  exact avoid _ ((mem_boundaryProducts k m T _).mpr ⟨ha, c, a, rfl⟩)

end Q478.Cover
