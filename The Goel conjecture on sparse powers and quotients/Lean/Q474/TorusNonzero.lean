import Q474.TorusIntegral
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

open AlgebraicGeometry AddMonoidAlgebra
namespace Q474.Geometry
open scoped Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α]

theorem torus_nonzero (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (r : AddMonoidAlgebra K (Option α → ℤ)) (hr : r ≠ 0) :
    ∃ b : ℕ, ∀ m, b < m → torusEvaluation (orbitTuple g hg m) r ≠ 0 := by
  have hp : PrimeSpectrum.zeroLocus {r} ≠ Set.univ := by
    rw [Ne, PrimeSpectrum.zeroLocus_eq_univ_iff, Set.singleton_subset_iff, nilradical_eq_zero]
    exact hr
  obtain ⟨b,hb⟩ := torus_exception_bound g hg hind _ (PrimeSpectrum.isClosed_zeroLocus _) hp
  refine ⟨b, fun m hm he => hm.not_ge (hb m ?_)⟩
  erw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change r ∈ (torusOrbit g hg m).support.asIdeal
  rw [Sp.support_asIdeal_field, RingHom.mem_ker, torusOrbit, Sp.toRingHom_pt]
  exact he

theorem torus_nonzero_family {ι : Type} [Finite ι]
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (r : ι → AddMonoidAlgebra K (Option α → ℤ)) (hr : ∀ i, r i ≠ 0) :
    ∃ b : ℕ, ∀ m, b < m → ∀ i, torusEvaluation (orbitTuple g hg m) (r i) ≠ 0 := by
  choose b hb using fun i => torus_nonzero g hg hind (r i) (hr i)
  obtain ⟨d,hd⟩ := (Set.finite_range b).bddAbove
  exact ⟨d, fun m hm i => hb i m (lt_of_le_of_lt (hd (Set.mem_range_self i)) hm)⟩

end Q474.Geometry
