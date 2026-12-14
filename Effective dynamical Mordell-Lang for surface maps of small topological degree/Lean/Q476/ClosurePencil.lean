import Q476.NormalNoetherian
import Q476.AlgoPencil
import Q476.AlgoCurves

/-! A pair of linear forms with no common zero on a possibly reducible curve. -/

namespace Q476.Algo

open TopologicalSpace GeomPencil
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [Infinite K] {d : ℕ}

private theorem exists_form_avoiding {ι : Type*} [Finite ι] (x : ι → NormalPoint K d) :
    ∃ L : Module.Dual K (Fin d → K), ∀ i, L (x i).val ≠ 0 := by
  let U := (⊤ : Submodule K (Module.Dual K (Fin d → K)))
  have avoids (i : ι) :
      ∃ L ∈ U, Module.Dual.eval K (Fin d → K) (x i).val L ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (normalPoint_ne_zero (x i))
    exact ⟨LinearMap.proj j, by simp [U], hj⟩
  obtain ⟨L, _, hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U
    (fun i => Module.Dual.eval K (Fin d → K) (x i).val) avoids
  exact ⟨L, hn⟩

/-- Avoid one point on each irreducible piece, then avoid the finitely many
remaining zeros. The two forms may coincide when the first has no zeros. -/
theorem exists_basefree_pair (Z : Set (NormalPoint K d)) (closed : IsClosed Z)
    (dim : topologicalKrullDim Z ≤ 1) :
    ∃ L M : Module.Dual K (Fin d → K), ∀ z : Z, L z.val.val ≠ 0 ∨ M z.val.val ≠ 0 := by
  classical
  obtain ⟨pieces, finite, closedPiece, irred, cover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible closed
  letI : Finite pieces := finite.to_subtype
  have nonempty (C : pieces) : ∃ z, z ∈ C.val := (irred C.val C.property).1
  choose p hp using nonempty
  obtain ⟨L, hL⟩ := exists_form_avoiding p
  let H := {z : NormalPoint K d | L z.val = 0}
  have closedH : IsClosed H := by
    simpa only [H, eval_linearPolynomial] using
      (isClosed_homogeneous_zero (homogeneous_linearPolynomial L))
  have finitePiece (C : Set (NormalPoint K d)) (hC : C ∈ pieces) : (C ∩ H).Finite := by
    have sub : C ⊆ Z := by
      rw [cover]
      exact fun _ hz => ⟨C, hC, hz⟩
    have dimC : topologicalKrullDim C ≤ 1 :=
      (Topology.IsEmbedding.inclusion sub).isInducing.topologicalKrullDim_le.trans dim
    letI : IrreducibleSpace C := isIrreducible_iff_irreducibleSpace.mp (irred C hC)
    apply curve_proper_finite C dimC _ Set.inter_subset_left ((closedPiece C hC).inter closedH)
    intro he
    have mem : p ⟨C, hC⟩ ∈ C ∩ H := by
      rw [he]
      exact hp ⟨C, hC⟩
    exact hL ⟨C, hC⟩ mem.2
  have finiteZeros : (Z ∩ H).Finite := by
    apply (finite.biUnion finitePiece).subset
    rintro z ⟨hz, hh⟩
    rw [cover] at hz
    obtain ⟨C, hC, hzC⟩ := hz
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC, hzC, hh⟩⟩
  letI : Finite (Z ∩ H : Set (NormalPoint K d)) := finiteZeros.to_subtype
  obtain ⟨M, hM⟩ := exists_form_avoiding (fun z : ↥(Z ∩ H) => z.val)
  refine ⟨L, M, fun z => ?_⟩
  by_cases hz : L z.val.val = 0
  · exact Or.inr (hM ⟨z.val, z.property, hz⟩)
  · exact Or.inl hz

end Q476.Algo
