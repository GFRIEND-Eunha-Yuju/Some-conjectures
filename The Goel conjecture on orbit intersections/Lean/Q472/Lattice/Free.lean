import Q472.Presentation.Presentation

/-!
Extract integer coordinates from the same residue certificate used to find
the relation lattice. The positive multiplier clears the denominators of
the coordinates and kills the torsion in the generated subgroup.
-/

namespace Q472.Lattice

open Q472.Presentation

variable {G : Type*} [AddCommGroup G] {s : ℕ}

structure Free (f : (Fin s → ℤ) →+ G) where
  rank : ℕ
  D : ℕ
  pos : 0 < D
  coord : (Fin s → ℤ) →+ (Fin rank → ℤ)
  spec : ∀ x, coord x = 0 ↔ D • f x = 0

variable [DecidableEq G] (f : (Fin s → ℤ) →+ G) (tests : FibreTests G)

private def readFree (c : Enumerate.Cert s) (hc : check f tests c = true) :
    Free f := by
  rcases c with ⟨r, p, D, u, Y⟩
  have valid := (check_iff f tests p D u Y).mp hc
  refine ⟨r, D, valid.2.1, Joint.coordinates Y, ?_⟩
  intro x
  obtain ⟨hp, _, hgood, hY⟩ := valid
  obtain ⟨hfree, hres⟩ :=
    (Columns.good_iff (f.comp (Columns.columns u)) p tests.noTorsion tests.divisible hp
      tests.free_spec tests.div_spec).mp hgood
  have hi := Q472.Geometry.ModP.injective_of_residue_test (f.comp (Columns.columns u))
    hp hfree hres
  rw [Joint.coordinates_spec f (Columns.columns u) D Y hY x]
  constructor
  · intro hx
    rw [hx, map_zero, map_zero]
  · intro hx
    apply hi
    change f (Columns.columns u (Joint.coordinates Y x)) = f (Columns.columns u 0)
    rw [hx, map_zero, map_zero]

/-- The division bound is used only to certify termination of the search. -/
def free (h : Q472.Presentation.PrimeExistence.BoundedDivision G) : Free f :=
  readFree f tests
    (Enumerate.select (check f tests) (certificate_exists f tests h))
    (Enumerate.select_spec (check f tests) (certificate_exists f tests h))

end Q472.Lattice
