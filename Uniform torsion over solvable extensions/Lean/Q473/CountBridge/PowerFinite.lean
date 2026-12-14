import Q473.CountBridge.Problems

/-! # Stability of finiteness and separation on iterated fibre powers -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u
variable {X B : Scheme.{u}} (x : X ⟶ B)

instance forget_locallyOfFiniteType [LocallyOfFiniteType x] (n : ℕ) :
    LocallyOfFiniteType (forget x n) := by
  change LocallyOfFiniteType (pullback.fst (base x n) x)
  infer_instance

instance base_locallyOfFiniteType [LocallyOfFiniteType x] (n : ℕ) :
    LocallyOfFiniteType (base x n) := by
  induction n with
  | zero =>
    change LocallyOfFiniteType (𝟙 B)
    infer_instance
  | succ n ih =>
    change LocallyOfFiniteType (forget x n ≫ base x n)
    let : LocallyOfFiniteType (base x n) := ih
    infer_instance

instance forget_quasiCompact [QuasiCompact x] (n : ℕ) :
    QuasiCompact (forget x n) := by
  change QuasiCompact (pullback.fst (base x n) x)
  infer_instance

instance base_quasiCompact [QuasiCompact x] (n : ℕ) :
    QuasiCompact (base x n) := by
  induction n with
  | zero =>
    change QuasiCompact (𝟙 B)
    infer_instance
  | succ n ih =>
    change QuasiCompact (forget x n ≫ base x n)
    let : QuasiCompact (base x n) := ih
    infer_instance

instance forget_isSeparated [IsSeparated x] (n : ℕ) :
    IsSeparated (forget x n) := by
  change IsSeparated (pullback.fst (base x n) x)
  infer_instance

instance base_isSeparated [IsSeparated x] (n : ℕ) :
    IsSeparated (base x n) := by
  induction n with
  | zero =>
    change IsSeparated (𝟙 B)
    infer_instance
  | succ n ih =>
    change IsSeparated (forget x n ≫ base x n)
    let : IsSeparated (base x n) := ih
    infer_instance

end Q473.CountBridge
