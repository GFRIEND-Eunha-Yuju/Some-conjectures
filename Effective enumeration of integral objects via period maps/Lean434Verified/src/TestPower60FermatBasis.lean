import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite

/-! A basis for the coordinate power map on a polynomial ring, allowing
independent identifications of the two rings with polynomial rings. -/
noncomputable section
namespace Q478.Power60.Fermat
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {σ R : Type} [Finite σ] [CommRing R] {n : ℕ}

/-- The exponents of the standard monomials lie in the half-open box `[0,n)^σ`. -/
def box (r : σ → Fin n) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (r i).val

private theorem decompose (hn : 0 < n) (d : σ →₀ ℕ) :
    ∃ (q : σ →₀ ℕ) (r : σ → Fin n), d = n • q + box r := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ d i / n),
    (fun i ↦ ⟨d i % n, Nat.mod_lt _ hn⟩), ?_⟩
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, box, Finsupp.coe_equivFunOnFinite_symm,
    smul_eq_mul]
  exact (Nat.div_add_mod _ _).symm

private theorem box_mod (q : σ →₀ ℕ) (r : σ → Fin n) (i : σ) :
    (n • q + box r) i % n = (r i).val := by
  simp only [Finsupp.add_apply, Finsupp.smul_apply, box, Finsupp.coe_equivFunOnFinite_symm,
    smul_eq_mul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt (r i).isLt]

private theorem decompose_eq (hn : 0 < n) (p q : σ →₀ ℕ) (s r : σ → Fin n) :
    n • p + box s = n • q + box r ↔ s = r ∧ p = q := by
  constructor
  · intro h
    have hs : s = r := by
      funext i
      apply Fin.ext
      rw [← box_mod p s i, h, box_mod]
    subst s
    exact ⟨rfl, (nsmul_right_inj hn.ne').mp (add_right_cancel h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

open scoped Classical in
private theorem box_coeff (hn : 0 < n) (f : MvPolynomial σ R) (q : σ →₀ ℕ)
    (r s : σ → Fin n) :
    (expand n f * monomial (box s) 1).coeff (n • q + box r) =
      if s = r then f.coeff q else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    by_cases h : s = r <;> simp [monomial_mul_monomial, decompose_eq hn, h]
  | add f g hf hg =>
    rw [map_add (expand n), add_mul]
    refine (congrArg₂ (· + ·) hf hg).trans ?_
    by_cases h : s = r <;> simp [h]

variable {A B : Type} [CommRing A] [CommRing B]
  (e : MvPolynomial σ R ≃+* A) (b : MvPolynomial σ R ≃+* B)

section
variable [Algebra A B] (hn : 0 < n)
  (h : ∀ f, algebraMap A B (e f) = b (expand n f))
include hn h

private theorem box_independent :
    LinearIndependent A (fun r : σ → Fin n ↦ b (monomial (box r) 1)) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro t a ha r hr
  have hsum : ∑ s ∈ t, expand n (e.symm (a s)) * monomial (box s) 1 = 0 := by
    apply b.injective
    rw [map_sum, map_zero, ← ha]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_mul, ← h, e.apply_symm_apply, Algebra.smul_def]
  apply e.symm.injective
  rw [map_zero]
  ext q
  have hc := congrArg (fun f : MvPolynomial σ R ↦ f.coeff (n • q + box r)) hsum
  simpa [coeff_sum, box_coeff hn, hr] using hc

private theorem box_spans :
    ⊤ ≤ Submodule.span A (Set.range (fun r : σ → Fin n ↦ b (monomial (box r) 1))) := by
  intro y hy
  clear hy
  obtain ⟨f, rfl⟩ := b.surjective y
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | monomial d c =>
    obtain ⟨q, r, rfl⟩ := decompose hn d
    have he : b (monomial (n • q + box r) c) = e (monomial q c) • b (monomial (box r) 1) := by
      rw [Algebra.smul_def, h, expand_monomial, ← map_mul, monomial_mul_monomial, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Explicit free basis of a polynomial power map in affine coordinates. -/
def powerBasis : Module.Basis (σ → Fin n) A B :=
  Module.Basis.mk (box_independent e b hn h) (box_spans e b hn h)

theorem powerBasis_apply (r : σ → Fin n) :
    powerBasis e b hn h r = b (monomial (box r) 1) :=
  Module.Basis.mk_apply _ _ _
end

/-- The source of the corresponding affine morphism is finite free and faithfully flat. -/
theorem finite_faithfullyFlat [Nontrivial R] (hn : 0 < n) (a : A →+* B)
    (h : ∀ f, a (e f) = b (expand n f)) : a.Finite ∧ a.FaithfullyFlat := by
  let := a.toAlgebra
  let : Nontrivial B := b.toEquiv.symm.nontrivial
  let v : Module.Basis (σ → Fin n) A B := powerBasis e b hn h
  let : Module.Free A B := Module.Free.of_basis v
  exact ⟨Module.Finite.of_basis v, inferInstanceAs (Module.FaithfullyFlat A B)⟩

#print axioms powerBasis
#print axioms powerBasis_apply
#print axioms finite_faithfullyFlat
end Q478.Power60.Fermat
