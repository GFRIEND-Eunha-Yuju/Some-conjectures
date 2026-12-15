import BigRaw
import BigDiv

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace Q478.External

/-- The canonical bundle can itself serve as the big error bundle once its
positive tensor power minus the hyperplane has a nonzero section. -/
theorem big_of_nonzero_section {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) [IsProper π]
    {K H : X.Line} {M : X.Modules} (rep : Comparison.Represents K M)
    (hH : H.IsAmple) {m : ℕ} (hm : 0 < m)
    (s : Γ(Geometry.Bridge.sheaf (K ^ m / H), ⊤)) (hs : s ≠ 0) :
    Big π M :=
  represented_big_of_eff_div π rep hH hm (eff_of_nonzero_section π _ s hs)

#print axioms big_of_nonzero_section

end Q478.External
