import Q472.Presentation.Bounded
import Q472.Presentation.Columns
import Q472.Presentation.Division
import Q472.Presentation.Enumerate
import Q472.Presentation.Joint
import Q472.Presentation.Maximal

/-!
Compute integer generators of all relations on a finite list in an additive
group. The inputs besides equality and group operations are two finite fibre
tests and bounded division, which is only used in the termination proof.
-/

namespace Q472.Presentation

open PrimeExistence

variable {G : Type*} [AddCommGroup G] {s : ℕ}

structure FibreTests (G : Type*) [AddCommGroup G] where
  noTorsion : ℕ → Bool
  divisible : ℕ → G → Bool
  free_spec : ∀ q : ℕ, 2 ≤ q →
    (noTorsion q = true ↔ ∀ b : G, (q : ℤ) • b = 0 → b = 0)
  div_spec : ∀ q : ℕ, 2 ≤ q → ∀ z : G,
    (divisible q z = true ↔ ∃ b : G, (q : ℤ) • b = z)

variable [DecidableEq G] (f : (Fin s → ℤ) →+ G) (tests : FibreTests G)

def check : Enumerate.Cert s → Bool
  | ⟨_, p, D, u, Y⟩ =>
    decide (2 ≤ p ∧ 0 < D ∧
      Columns.good (f.comp (Columns.columns u)) p tests.noTorsion tests.divisible = true ∧
      ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (Columns.columns u (Y i)))

theorem check_iff {r : ℕ} (p D : ℕ) (u : Fin r → Fin s → ℤ)
    (Y : Fin s → Fin r → ℤ) :
    check f tests ⟨r, p, D, u, Y⟩ = true ↔
      2 ≤ p ∧ 0 < D ∧
      Columns.good (f.comp (Columns.columns u)) p tests.noTorsion tests.divisible = true ∧
      ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (Columns.columns u (Y i)) := by
  simp only [check, decide_eq_true_eq]

theorem certificate_exists (h : BoundedDivision G) :
    ∃ c : Enumerate.Cert s, check f tests c = true := by
  obtain ⟨r, ι, hi, hs⟩ := Maximal.exists_independent_cover f
  obtain ⟨p, hp, hfree, hres⟩ := exists_good_of_bounded h (f.comp ι) hi
  obtain ⟨D, hD, Y, hY⟩ := Joint.common_columns f ι hs
  obtain ⟨u, hu⟩ := Columns.columns_of_hom ι
  refine ⟨⟨r, p, D, u, Y⟩, (check_iff f tests p D u Y).mpr ?_⟩
  rw [hu]
  exact ⟨hp.two_le, hD, (Columns.good_iff (f.comp ι) p tests.noTorsion tests.divisible
    hp.two_le tests.free_spec tests.div_spec).mpr ⟨hfree, hres⟩, hY⟩

def fromCertificate : Enumerate.Cert s → Finset (Fin s → ℤ)
  | ⟨_, _, D, u, Y⟩ => Division.generators (Joint.relations (Columns.columns u) D Y) f D

theorem checked_kernel (c : Enumerate.Cert s) (hc : check f tests c = true)
    (x : Fin s → ℤ) :
    f x = 0 ↔ x ∈ Submodule.span ℤ (↑(fromCertificate f c) : Set (Fin s → ℤ)) := by
  rcases c with ⟨r, p, D, u, Y⟩
  obtain ⟨hp, hD, hgood, hY⟩ := (check_iff f tests p D u Y).mp hc
  obtain ⟨hfree, hres⟩ :=
    (Columns.good_iff (f.comp (Columns.columns u)) p tests.noTorsion tests.divisible hp
      tests.free_spec tests.div_spec).mp hgood
  have hi := Q472.Geometry.ModP.injective_of_residue_test (f.comp (Columns.columns u)) hp
    hfree hres
  obtain ⟨hz, hcover⟩ := Joint.certify f (Columns.columns u) hi D Y hY
  exact Division.kernel_iff (Joint.relations (Columns.columns u) D Y) f D hD hz hcover x

/-- Terminating certificate search followed by finite residue enumeration. -/
def kernelGenerators (h : BoundedDivision G) : Finset (Fin s → ℤ) :=
  fromCertificate f (Enumerate.select (check f tests) (certificate_exists f tests h))

theorem kernelGenerators_spec (h : BoundedDivision G) (x : Fin s → ℤ) :
    f x = 0 ↔ x ∈ Submodule.span ℤ (↑(kernelGenerators f tests h) : Set (Fin s → ℤ)) :=
  checked_kernel f tests _
    (Enumerate.select_spec (check f tests) (certificate_exists f tests h)) x

end Q472.Presentation
