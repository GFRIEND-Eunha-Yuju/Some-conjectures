import Q473.CountBridge.PowerFinite

/-! # Noetherian parameter spaces and the open locus of proper slices -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Q473.Height

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k]

theorem problem_noetherian_base (P : Problem k)
    [LocallyOfFiniteType P.β] [QuasiCompact P.β] :
    AlgebraicGeometry.IsNoetherian P.B := by
  rw [AlgebraicGeometry.isNoetherian_iff]
  exact ⟨LocallyOfFiniteType.isLocallyNoetherian P.β,
    QuasiCompact.compactSpace_of_compactSpace P.β⟩

theorem problem_noetherian (P : Problem k)
    [LocallyOfFiniteType P.β] [QuasiCompact P.β] :
    NoetherianSpace P.parameters := by
  have : AlgebraicGeometry.IsNoetherian P.B := problem_noetherian_base P
  infer_instance

theorem slice_parameters_open {X B : Scheme.{u}} (x : X ⟶ B)
    (β : B ⟶ ptSpec k) [Smooth x] (n : ℕ) {Z : Set (power x (n + 1))}
    (h : IsClosed Z) : IsOpen (onSlice x β n Z).parameters :=
  (isClosed_wholeFiberLocus (forget_isOpenMap_of_smooth x n) h).isOpen_compl

end Q473.CountBridge
