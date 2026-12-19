import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.Data.Complex.Basic

open AlgebraicGeometry CategoryTheory

namespace Positive

theorem nf_cover {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [Smooth π] [CompactSpace X] :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i, IsIntegral (U i).toScheme) ∧
      ∀ x : X, ∃ i, x ∈ U i := by
  classical
  have local_cover (x : X) :
      ∃ U : X.Opens, IsAffineOpen U ∧ IsIntegral U.toScheme ∧ x ∈ U := by
    let C : X.Opens := ⟨irreducibleComponent x,
      (π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)).2⟩
    obtain ⟨U, hU, hx, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (U := C) (x := x) mem_irreducibleComponent
    have hIr : IsIrreducible (U : Set X) := by
      refine ⟨⟨x, hx⟩, ?_⟩
      intro s t hs ht h₁ h₂
      obtain ⟨a, ha, has⟩ := h₁
      obtain ⟨b, hb, hbt⟩ := h₂
      have hc : IsIrreducible (C : Set X) := isIrreducible_irreducibleComponent
      obtain ⟨z, _, ⟨hz, hzs⟩, _, hzt⟩ := hc.2 _ _ (U.2.inter hs) (U.2.inter ht)
        ⟨a, hsub ha, ha, has⟩ ⟨b, hsub hb, hb, hbt⟩
      exact ⟨z, hz, hzs, hzt⟩
    letI : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIr
    exact ⟨U, hU, (U.ι ≫ π).isIntegral_of_smooth, hx⟩
  choose U ha hi hx using local_cover
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => (U x : Set X))
    (fun x _ => (U x).2.mem_nhds (hx x))
  refine ⟨↥s, inferInstance, fun i => U i.val, fun i => ha i.val, fun i => hi i.val, ?_⟩
  intro x
  obtain ⟨i, hix⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, h⟩ := Set.mem_iUnion.mp hix
  exact ⟨⟨i, his⟩, h⟩

#print axioms nf_cover

end Positive
