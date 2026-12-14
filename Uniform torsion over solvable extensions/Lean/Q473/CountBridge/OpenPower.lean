import Q473.CountBridge.Power
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u

variable {X B : Scheme.{u}}

instance forget_universallyOpen (x : X ⟶ B) [UniversallyOpen x] (n : ℕ) :
    UniversallyOpen (forget x n) := by
  change UniversallyOpen (pullback.fst (base x n) x)
  infer_instance

theorem forget_isOpenMap (x : X ⟶ B) [UniversallyOpen x] (n : ℕ) :
    IsOpenMap (forget x n) :=
  (forget x n).isOpenMap

theorem forget_isOpenMap_of_smooth (x : X ⟶ B) [Smooth x] (n : ℕ) :
    IsOpenMap (forget x n) :=
  forget_isOpenMap x n

end Q473.CountBridge
