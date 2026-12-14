import Q473.CountBridge.Hereditary
import Q473.CountBridge.BaseNoetherian
import Q473.CountBridge.PowerFinite

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.CountBridge
universe u

variable {k : Type u} [Field k]

structure Controlled (good : VarietyProperty.{u}) (P : Problem k) : Prop where
  baseFt : LocallyOfFiniteType P.β
  baseQc : QuasiCompact P.β
  familyFt : LocallyOfFiniteType P.x
  familyQc : QuasiCompact P.x
  parameters : IsOpen P.parameters ∨ IsClosed P.parameters
  locus : IsClosed P.locus
  fibers : P.goodFibers good

variable {good : VarietyProperty.{u}} {P : Problem k}

theorem Controlled.noetherian (h : Controlled good P) : NoetherianSpace P.parameters := by
  have := h.baseFt
  have := h.baseQc
  exact problem_noetherian P

variable {X B : Scheme.{u}} (x : X ⟶ B) (β : B ⟶ ptSpec k)
  [LocallyOfFiniteType x] [QuasiCompact x] [LocallyOfFiniteType β] [QuasiCompact β]

theorem controlled_base
    (h : (onParameters x β Set.univ).goodFibers good) {Z : Set B} (hZ : IsClosed Z) :
    Controlled good (onParameters x β Z) :=
  ⟨inferInstanceAs (LocallyOfFiniteType β), inferInstanceAs (QuasiCompact β),
    inferInstanceAs (LocallyOfFiniteType x), inferInstanceAs (QuasiCompact x),
    .inr hZ, isClosed_univ, goodFibers_onParameters h Z⟩

theorem controlled_slice [Smooth x]
    (h : (onParameters x β Set.univ).goodFibers good)
    (n : ℕ) {Z : Set (power x (n+1))} (hZ : IsClosed Z) :
    Controlled good (onSlice x β n Z) :=
  ⟨inferInstanceAs (LocallyOfFiniteType (base x n ≫ β)),
    inferInstanceAs (QuasiCompact (base x n ≫ β)),
    inferInstanceAs (LocallyOfFiniteType (forget x n)),
    inferInstanceAs (QuasiCompact (forget x n)),
    .inl (slice_parameters_open x β n hZ), hZ, goodFibers_onSlice h n Z⟩

end Q473.CountBridge
