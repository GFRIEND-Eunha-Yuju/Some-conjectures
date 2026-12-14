import Q472.Spectrum.Branch
import Q472.Spectrum.Search

/-!
# Finding finite spectral certificates in a presented splitting field

The execution interface takes a field with arithmetic, decidable equality
and encodings of scalars and vectors. The splitting hypothesis is used to
prove termination, not as an oracle during the search. The caller supplies
a positive step divisible by the factorial bound on the field degree.
-/

namespace Q472.Spectrum.Produce

open Branch

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
  [DecidableEq K] [Encodable K] [Encodable (ι → K)]

/-- A finite power test covers every positive exponent when the test
exponent kills the roots of unity of the field. -/
theorem powers_iff (s : Finset K) (M : ℕ) (hpos : 0 < M)
    (hM : (2 * Module.finrank ℚ K).factorial ∣ M) :
    Verify.checkPowers s M = true ↔ Separated s := by
  rw [Verify.checkPowers_iff]
  constructor
  · rintro ⟨hone, hinj⟩ a b ha hb n hn he
    have hpow : a ^ M = b ^ M := by
      apply Torsion.power_eq_of_dvd K M hM a b n hn
      rw [← pow_mul, ← pow_mul, Nat.mul_comm M n, pow_mul, pow_mul, he]
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact hinj ha hb hpow
    · exact hone a ha (by simpa using hpow)
    · exact (hone b hb (by simpa using hpow.symm)).symm
    · rfl
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha he
      exact h a 1 (Or.inl ha) (Or.inr rfl) M hpos (by simpa using he)
    · intro a ha b hb he
      exact h a b (Or.inl ha) (Or.inl hb) M hpos he

variable (A : Matrix ι ι K) (z : ι → K) (M r : ℕ)

/-- Compute only data from the branch and the field representation. -/
def certificate (h : A.toLin'.charpoly.Splits) : Search.Table K ι :=
  Search.findTable (A ^ M) ((A ^ (M * Fintype.card ι + r)).mulVec z)
    (Branch.exists_checked A z h M r)

theorem certificate_ok (h : A.toLin'.charpoly.Splits) :
    Branch.check A z M r (Fintype.card ι)
      (Search.roots (certificate A z M r h))
      (Search.vectors (certificate A z M r h))
      (Search.indices (certificate A z M r h)) = true :=
  Search.findTable_spec (A ^ M) ((A ^ (M * Fintype.card ι + r)).mulVec z)
    (Branch.exists_checked A z h M r)

/-- Each branch produced by the finite search has the promised
coefficients, power separation and original iteration indices. -/
theorem certificate_spec (h : A.toLin'.charpoly.Splits)
    (hM : (2 * Module.finrank ℚ K).factorial ∣ M) :
    ∃ D : Data A.toLin' z M r (Fintype.card ι),
      D.s = Search.roots (certificate A z M r h) ∧
      D.x = Search.vectors (certificate A z M r h) ∧
      D.d = Search.indices (certificate A z M r h) ∧ Separated D.s ∧
      ∀ (n : ℕ) (l : ι), (A ^ (M * (n + Fintype.card ι) + r)).mulVec z l =
        ∑ i : ↥D.s, (D.base i : K) ^ n * (D.poly i l).eval (n : K) := by
  obtain ⟨D, hs, hx, hd⟩ :=
    (Branch.check_iff A z M r (Fintype.card ι) _ _ _).mp (certificate_ok A z M r h)
  refine ⟨D, hs, hx, hd, D.separated h (Torsion.power_eq_of_dvd K M hM), ?_⟩
  intro n l
  have he := D.expansion n l
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply] at he
  exact he

end Q472.Spectrum.Produce
