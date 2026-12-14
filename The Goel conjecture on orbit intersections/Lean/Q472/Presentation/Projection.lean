import Q472.Presentation.Presentation
import Q472.Presentation.Retraction

/-!
Extract an integral projection onto a free summand of the coefficient
lattice directly from a successful presentation certificate. The kernel is
exactly the preimage of torsion. Only the displayed annihilator is needed
for the finite states.
-/

namespace Q472.Presentation

variable {G : Type*} [AddCommGroup G] {s r : ℕ}

structure Projection (f : (Fin s → ℤ) →+ G) where
  modulus : ℕ
  positive : 0 < modulus
  project : (Fin s → ℤ) →+ (Fin s → ℤ)
  detects : ∀ x, project x = 0 ↔ modulus • f x = 0
  idem : ∀ x, project (project x) = project x

namespace Projection

variable (f : (Fin s → ℤ) →+ G)

def ofTables (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (hi : Function.Injective (f.comp ι))
    (D : ℕ) (hD : 0 < D) (Y : Fin s → Fin r → ℤ)
    (hY : ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (ι (Y i))) :
    Projection f := by
  have hleft (y : Fin r → ℤ) : Joint.coordinates Y (ι y) = D • y := by
    apply hi
    change f (ι (Joint.coordinates Y (ι y))) = f (ι (D • y))
    rw [← Joint.coordinates_spec f ι D Y hY, map_nsmul, map_nsmul]
  let P := Retraction.select (Joint.coordinates Y) ι D hD hleft
  have hP : (∀ x, Joint.coordinates Y (P x) = Joint.coordinates Y x) ∧
      ∀ x, Joint.coordinates Y x = 0 → P x = 0 :=
    Retraction.select_spec (Joint.coordinates Y) ι D hD hleft
  refine ⟨D, hD, P, ?_, ?_⟩
  · intro x
    rw [Joint.coordinates_spec f ι D Y hY]
    constructor
    · intro hx
      rw [← hP.1 x, hx, map_zero, map_zero, map_zero]
    · intro hx
      apply hP.2
      apply hi
      change f (ι (Joint.coordinates Y x)) = f (ι 0)
      rw [hx, map_zero, map_zero]
  · intro x
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hP.2 _ (by rw [map_sub, hP.1, sub_self])

variable [DecidableEq G] (tests : FibreTests G)

def ofCertificate (c : Enumerate.Cert s) (hc : check f tests c = true) : Projection f := by
  rcases c with ⟨r, p, D, u, Y⟩
  have ht := (check_iff f tests p D u Y).mp hc
  have hgood := (Columns.good_iff (f.comp (Columns.columns u)) p
    tests.noTorsion tests.divisible ht.1 tests.free_spec tests.div_spec).mp ht.2.2.1
  exact ofTables f (Columns.columns u)
    (Q472.Geometry.ModP.injective_of_residue_test _ ht.1 hgood.1 hgood.2)
    D ht.2.1 Y ht.2.2.2

def compute (h : PrimeExistence.BoundedDivision G) : Projection f :=
  ofCertificate f tests _
    (Enumerate.select_spec (check f tests) (certificate_exists f tests h))

end Projection
end Q472.Presentation
