import Mathlib
namespace Cz

def r (A : Finset ℤ) (k : ℕ) := (A.filter fun a => a + (k : ℤ) ∈ A).card

end Cz
