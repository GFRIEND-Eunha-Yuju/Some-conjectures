import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Ring

namespace Q474.Decision

noncomputable section

variable {R α : Type*} [CommRing R]

def polynomialWeights (α : Type*) : (α →₀ ℕ) →+ (α → ℤ) where
  toFun u := fun i => u i
  map_zero' := by ext; simp
  map_add' := by intro u v; ext; simp

def laurentMap (R α : Type*) [CommRing R] :
    MvPolynomial α R →+* AddMonoidAlgebra R (α → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom R (polynomialWeights α)

theorem laurentMap_injective : Function.Injective (laurentMap R α) := by
  have hi : Function.Injective (polynomialWeights α) := by
    intro u v h
    ext i
    exact Int.ofNat_inj.mp (congrFun h i)
  exact AddMonoidAlgebra.mapDomain_injective hi

theorem laurentMap_single (u : α →₀ ℕ) (a : R) :
    laurentMap R α (AddMonoidAlgebra.single u a) =
      AddMonoidAlgebra.single (polynomialWeights α u) a := by
  exact AddMonoidAlgebra.mapDomain_single

/-- Negative exponents can be cleared by a monomial. -/
theorem laurent_den [Finite α] (z : AddMonoidAlgebra R (α → ℤ)) :
    ∃ p q : MvPolynomial α R, IsUnit (laurentMap R α q) ∧
      z * laurentMap R α q = laurentMap R α p := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 1, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨p, q, hq, hp⟩ := hx
    obtain ⟨s, t, ht, hs⟩ := hy
    refine ⟨p * t + s * q, q * t, by rw [map_mul]; exact hq.mul ht, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hp, ← hs]
    ring
  | single u a =>
    let p : α →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (u i).toNat
    let q : α →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-u i).toNat
    have he : u + polynomialWeights α q = polynomialWeights α p := by
      funext i
      change u i + ((-u i).toNat : ℤ) = ((u i).toNat : ℤ)
      omega
    refine ⟨AddMonoidAlgebra.single p a, AddMonoidAlgebra.single q 1, ?_, ?_⟩
    · rw [laurentMap_single]
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-(polynomialWeights α q)) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
        ← AddMonoidAlgebra.one_def]
    · rw [laurentMap_single, laurentMap_single, AddMonoidAlgebra.single_mul_single, he, mul_one]

theorem addLaurent_ufd (R α : Type*) [CommRing R] [UniqueFactorizationMonoid R]
    [Finite α] : UniqueFactorizationMonoid (AddMonoidAlgebra R (α → ℤ)) := by
  let f := laurentMap R α
  let S : Submonoid (MvPolynomial α R) :=
    { carrier := {p | IsUnit (f p)}
      one_mem' := show IsUnit (f 1) by simp
      mul_mem' := fun {p q} (hp : IsUnit (f p)) (hq : IsUnit (f q)) =>
        show IsUnit (f (p * q)) by rw [map_mul]; exact hp.mul hq }
  let g : S.LocalizationMap (AddMonoidAlgebra R (α → ℤ)) :=
    f.toMonoidHom.toLocalizationMap (S := S) (fun s => s.property)
      (fun z => by
        obtain ⟨p, q, hq, h⟩ := laurent_den z
        exact ⟨(p, ⟨q, hq⟩), h⟩)
      (fun x y h => ⟨1, by rw [show x = y from laurentMap_injective h]⟩)
  exact g.uniqueFactorizationMonoid

theorem laurent_ufd (R α : Type*) [CommRing R] [UniqueFactorizationMonoid R]
    [Finite α] : UniqueFactorizationMonoid (MonoidAlgebra R (Multiplicative (α → ℤ))) :=
  (AddMonoidAlgebra.toMultiplicative R (α → ℤ)).toMulEquiv.uniqueFactorizationMonoid
    (addLaurent_ufd R α)

private theorem field_ufd (K : Type*) [Field K] : UniqueFactorizationMonoid K := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha =>
    ⟨0, by simp, ?_⟩
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr ha
  exact ⟨u, by simpa using hu⟩

theorem laurent_field_ufd (K α : Type*) [Field K] [Finite α] :
    UniqueFactorizationMonoid (MonoidAlgebra K (Multiplicative (α → ℤ))) := by
  let := field_ufd K
  exact laurent_ufd K α

theorem laurent_polynomial_ufd (K α : Type*) [Field K] [Finite α] :
    UniqueFactorizationMonoid (MonoidAlgebra (Polynomial K) (Multiplicative (α → ℤ))) := by
  let := field_ufd K
  exact laurent_ufd (Polynomial K) α

end

end Q474.Decision
