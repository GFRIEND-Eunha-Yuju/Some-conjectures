import Q475.DenominatorBlocks
import Q475.DenominatorClosed
import Q475.StabilizerBlocks
import Q475.StabilizerCoord
import Q475.StabilizerDimension
import Q475.StabilizerFinite
import Q475.StabilizerOne
import Q475.StabilizerRows

namespace Q475

/-- A positive-dimensional multiplicative stabilizer would supply infinitely
many points over every value of an invariant projection of dimension n.
For n = 1 the additive coordinate provides that projection. -/
theorem strictRotund_stabilizer_finite {n : ℕ} (hn : 0 < n)
    (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V) (hir : Irred V)
    (ha : AddFree V) (hd : DimLE V n) (hs : StrictRotund V) :
    (pureStabilizer V).Finite := by
  obtain ⟨B, hB, hst⟩ := denominator_blocks V ht (denominator_closed V hc)
  refine stabilizer_finite_full V B ?_ (fun z hz b hb => stabilizer_blocks V b (hB b hb) z hz)
  by_contra hproper
  obtain ⟨A, z, i, hA, hinj, hz, hrow⟩ := stabilizer_rows hn V B hproper hst
  by_cases he : n = 1
  · subst n
    exact stabilizer_dimension V ht hd z i hinj hz _
      (fun _ => addForm_mem_coord V (fun _ : Fin 1 => (1 : ℤ)))
      (stabilizer_one V hir ha) (by intros; rfl)
  have hproj : RowDimGE V A n := by
    simpa only [Nat.sub_add_cancel hn] using hs (n-1) A (by omega) (by omega) hA
  obtain ⟨f, hf, hind⟩ := hproj
  have H (s : ℝ) (j : Fin n) :=
    stabilizer_coord V ht A (z s) (hz s) (hrow s) (f j) (hf j)
  exact stabilizer_dimension V ht hd z i hinj hz f (fun j => (H 0 j).1)
    hind (fun s j => (H s j).2)

end Q475
