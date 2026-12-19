import PositiveGenericRadical

open MvPolynomial AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
namespace Positive
noncomputable section
variable {k F σ : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def gluePolynomial (i : σ) (m d : ℕ)
    (B a b : Fin r → MvPolynomial σ k) : MvPolynomial (Option σ) k :=
  (∑ j, bind₁ (fun l => X (some l) * X none) (b j) * rename some (B j) ^ m) -
    X (some i) ^ d * rename some (∑ j, a j * B j ^ m)

theorem gluePolynomial_eval (i : σ) (m d : ℕ) (B a b : Fin r → MvPolynomial σ k)
    (u : σ → F) :
    aeval (fun j : Option σ => j.elim (u i)⁻¹ u) (gluePolynomial i m d B a b) =
      (∑ j, aeval (fun l => u l / u i) (b j) * aeval u (B j) ^ m) -
        u i ^ d * aeval u (∑ j, a j * B j ^ m) := by
  unfold gluePolynomial
  rw [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_rename]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, aeval_bind₁, map_pow, aeval_rename]
  simp only [map_mul, aeval_X, Option.elim_some, Option.elim_none, div_eq_mul_inv]
  rfl

def GlueTest (I : Ideal (MvPolynomial σ k)) (m d : ℕ)
    (B a : Fin r → MvPolynomial σ k) (b : σ → Fin r → MvPolynomial σ k) : Prop :=
  (∑ j, a j * B j ^ m) ∉ I ∧
    ∀ i, gluePolynomial i m d B a (b i) ∈
      (I.map (rename some) + Ideal.span {X (some i) * X none - 1}).radical

set_option maxHeartbeats 2000000
theorem glueTest_iff {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp k}
    (P : Patch π) [Nonempty P.U] (m d : ℕ)
    (B a : Fin r → MvPolynomial (Fin P.n) k)
    (b : Fin P.n → Fin r → MvPolynomial (Fin P.n) k) :
    letI := π.spFn.toAlgebra
    let u := P.ev Y.ptFn
    GlueTest P.ideal m d B a b ↔
      ∃ w : Y.Fn, w ≠ 0 ∧ w = ∑ j, aeval u (a j) * aeval u (B j) ^ m ∧
        ∀ i, u i ≠ 0 → (∑ j, aeval (fun l => u l / u i) (b i j) * aeval u (B j) ^ m) =
          u i ^ d * w := by
  letI := π.spFn.toAlgebra
  let u := P.ev Y.ptFn
  have he : (∑ j, a j * B j ^ m) ∉ P.ideal ↔
      (∑ j, aeval u (a j) * aeval u (B j) ^ m) ≠ 0 := by
    rw [generic_kernel P]
    change aeval u (∑ j, a j * B j ^ m) ≠ 0 ↔ _
    simp only [map_sum, map_mul, map_pow]
  unfold GlueTest
  rw [he]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨_,hn,rfl,fun i hi => ?_⟩
    have hz := (generic_radical_iff P i _).mp (h i) hi
    rw [gluePolynomial_eval, sub_eq_zero] at hz
    simpa only [map_sum,map_mul,map_pow] using hz
  · rintro ⟨w,hn,rfl,h⟩
    refine ⟨hn,fun i => (generic_radical_iff P i _).mpr (fun hi => ?_)⟩
    rw [gluePolynomial_eval, sub_eq_zero]
    simpa only [map_sum,map_mul,map_pow] using h i hi

#print axioms glueTest_iff
end
end Positive
