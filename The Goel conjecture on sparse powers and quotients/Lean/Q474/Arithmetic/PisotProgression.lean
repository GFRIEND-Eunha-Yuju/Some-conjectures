import Q474.Arithmetic.Evaluation
import Q474.Arithmetic.Pisot

/-! Passing from a power sum to a progression and back to a simple root. -/
namespace Q474.Arithmetic
open scoped BigOperators

variable {K Γ ι : Type*} [Field K] [CommGroup Γ]

/-- A finite expression in a character of any exponent group gives a simple sum. -/
theorem simple_of_orbit (χ : Γ →* Kˣ) (P : MonoidAlgebra K Γ) :
    SimpleRepresentation (fun m => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m P) := by
  have h := simple_of_expansion P.coeff.support (fun i => P.coeff i) χ
  have he : (fun m => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m P) =
      (fun m => ∑ i ∈ P.coeff.support, P.coeff i * (χ i : K) ^ m) := by
    funext m
    exact orbitEval_expansion (RingHom.id K) ((Units.coeHom K).comp χ) m P
  rw [he]
  exact h

/-- The w-th powers of the roots have been expressed in the chosen group.
Equal exponents automatically coalesce in the sum of singletons. -/
theorem simple_progression_algebra (s : Finset ι) (c : ι → K) (b : ι → Kˣ)
    (w r : ℕ) (χ : Γ →* Kˣ) (g : ι → Γ) (hg : ∀ i ∈ s, χ (g i) = b i ^ w) (m : ℕ) :
    (∑ i ∈ s, c i * (b i : K) ^ (w * m + r)) =
      orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m
        (∑ i ∈ s, MonoidAlgebra.single (g i) (c i * (b i : K) ^ r)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orbitEval_single]
  change c i * (b i : K) ^ (w * m + r) = c i * (b i : K) ^ r * (χ (g i) : K) ^ m
  rw [hg i hi, Units.val_pow_eq_pow_val, Nat.add_comm (w * m) r, pow_add, pow_mul, mul_assoc]

theorem simple_progression {a : ℕ → K} (ha : SimpleRepresentation a) (w r : ℕ) :
    SimpleRepresentation (fun m => a (w * m + r)) := by
  obtain ⟨s, c, h⟩ := simple_expansion ha
  refine ⟨∑ i ∈ s, MonoidAlgebra.single (i ^ w) (c i * (i : K) ^ r), fun m => ?_⟩
  change a (w * m + r) = _
  rw [h]
  exact simple_progression_algebra s c (fun i => i) w r (MonoidHom.id Kˣ)
    (fun i => i ^ w) (fun _ _ => rfl) m

variable [Fintype ι] {c u : K} {d w : ℕ} {f : ι → ℕ → K}

theorem pisotRoot_simple (b : K) (hu : u ≠ 0) (d w : ℕ) (e : ι → ℕ)
    (hf : ∀ i, SimpleRepresentation (f i)) : SimpleRepresentation (pisotRoot b u d w f e) :=
  simple_root_product b (Units.mk0 (u ^ (w / d)) (pow_ne_zero _ hu))
    f (fun i => e i / d) hf

/-- The factorization is a group-algebra equality before evaluation. -/
theorem pisot_progression_of_factorization (χ : Γ →* Kˣ) (P : MonoidAlgebra K Γ)
    (g : Γ) (hg : (χ g : K) = u ^ w) (F : ι → MonoidAlgebra K Γ) (e : ι → ℕ)
    (hP : P = MonoidAlgebra.single g c * ∏ i, F i ^ e i) (m : ℕ) :
    orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m P =
      pisotValue c u w (fun i n => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) n (F i)) e m := by
  rw [hP, map_mul, orbitEval_single, map_prod]
  simp only [map_pow, pisotValue]
  rw [← hg]
  rfl

/-- A simple root on every index of a progression, or the effective strict
bound M on the progression parameter of each hit. -/
theorem pisot_simple_dichotomy {a : ℕ → K} (r : ℕ)
    (hc : c ≠ 0) (hu : u ≠ 0) (hw : d ∣ w) (e : ι → ℕ)
    (ha : ∀ m, a (w * m + r) = pisotValue c u w f e m)
    (hs : ∀ i, SimpleRepresentation (f i)) (M : ℕ) (hf : ∀ m ≥ M, ∀ i, f i m ≠ 0)
    (hiso : ∀ m ≥ M, PisotIsolated c u f m) :
    (∃ b : K, b ^ d = c ∧ SimpleRepresentation (pisotRoot b u d w f e) ∧
      ∀ m, pisotRoot b u d w f e m ^ d = a (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M) := by
  rcases pisot_dichotomy hc hu hw e M hf hiso with ⟨b, hb, H⟩ | H
  · exact Or.inl ⟨b, hb, pisotRoot_simple b hu d w e hs, fun m => (H m).trans (ha m).symm⟩
  · right
    intro m hit
    rw [ha m] at hit
    exact H m hit

/-- The progression polynomial can vanish through cancellation before
factorization. The zero sequence is its simple root. -/
theorem pisot_zero_progression {κ : Type*} (s : Finset κ) (a : κ → K) (b : κ → Kˣ)
    (w r : ℕ) (χ : Γ →* Kˣ) (g : κ → Γ) (hg : ∀ i ∈ s, χ (g i) = b i ^ w)
    (hz : (∑ i ∈ s, MonoidAlgebra.single (g i) (a i * (b i : K) ^ r)) = 0)
    (hd : d ≠ 0) :
    SimpleRepresentation (fun _ : ℕ => (0 : K)) ∧
      ∀ m : ℕ, (0 : K) ^ d = ∑ i ∈ s, a i * (b i : K) ^ (w * m + r) := by
  constructor
  · refine ⟨0, fun m => ?_⟩
    rw [map_zero]
  · intro m
    rw [zero_pow hd, simple_progression_algebra s a b w r χ g hg m, hz, map_zero]

/-- The input is a finite power sum together with a factorization in the
chosen exponent group. No identity of the recurrence with a power is assumed. -/
theorem pisot_power_sum_dichotomy {κ : Type*} (s : Finset κ) (a : κ → K) (b : κ → Kˣ)
    (r : ℕ) (χ : Γ →* Kˣ) (g : κ → Γ) (hg : ∀ i ∈ s, χ (g i) = b i ^ w)
    (hc : c ≠ 0) (hu : u ≠ 0) (hw : d ∣ w) (z : Γ) (hz : (χ z : K) = u ^ w)
    (F : ι → MonoidAlgebra K Γ) (e : ι → ℕ)
    (hP : (∑ i ∈ s, MonoidAlgebra.single (g i) (a i * (b i : K) ^ r)) =
      MonoidAlgebra.single z c * ∏ i, F i ^ e i)
    (M : ℕ)
    (hf : ∀ m ≥ M, ∀ i, orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m (F i) ≠ 0)
    (hiso : ∀ m ≥ M, PisotIsolated c u
      (fun i n => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) n (F i)) m) :
    (∃ B : ℕ → K, SimpleRepresentation B ∧
      ∀ m, B m ^ d = ∑ i ∈ s, a i * (b i : K) ^ (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = ∑ i ∈ s, a i * (b i : K) ^ (w * m + r)) → m < M) := by
  have h := pisot_simple_dichotomy
    (a := fun n => ∑ i ∈ s, a i * (b i : K) ^ n)
    (f := fun i n => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) n (F i))
    r hc hu hw e
    (fun m => (simple_progression_algebra s a b w r χ g hg m).trans
      (pisot_progression_of_factorization χ _ z hz F e hP m))
    (fun i => simple_of_orbit χ (F i)) M hf hiso
  rcases h with ⟨_, _, hs, hp⟩ | hfin
  · exact Or.inl ⟨_, hs, hp⟩
  · exact Or.inr hfin

end Q474.Arithmetic
