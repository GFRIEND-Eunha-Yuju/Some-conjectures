import Mathlib

open scoped TensorProduct

namespace Positive

theorem ret_descent {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Finite G] [Module.FaithfullyFlat A B]
    (e : (B ⊗[A] B) ≃ₐ[B] (G → B)) : Algebra.Etale A B := by
  letI : Algebra.Etale B (B ⊗[A] B) := Algebra.Etale.of_equiv e.symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B

end Positive
