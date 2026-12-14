import Q474.Arithmetic.PureDivisor

namespace Q474.Arithmetic
open Q474.Geometry MonoidAlgebra
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ
local notation "L" => AddMonoidAlgebra K (Option ι → ℤ)

theorem torus_multiplier_of_no_excess (p : Fin n → L) (hp : ∀ i, Prime (p i))
    (f e : Fin n → ℕ) (a u : L) (hu : IsUnit u)
    (h : ∀ i, 1 < ((p i).coeff.support.image (fun w => w ∘ some)).card → e i ≤ f i) :
    ∃ c : Polynomial K, c ≠ 0 ∧
      (u * ∏ i, p i ^ e i) ∣ torusEmbed (single (1 : Λ) c) * (a * ∏ i, p i ^ f i) := by
  have hc (i) : ∃ c : Polynomial K, c ≠ 0 ∧
      p i ^ e i ∣ torusEmbed (single (1 : Λ) c) * p i ^ f i := by
    by_cases he : e i ≤ f i
    · exact ⟨1,one_ne_zero,dvd_mul_of_dvd_right (pow_dvd_pow _ he) _⟩
    obtain ⟨c,hn,hd⟩ := pure_divisor_lift (p i) (hp i).ne_zero (mt (h i) he)
    refine ⟨c ^ e i,pow_ne_zero _ hn,dvd_mul_of_dvd_left ?_ _⟩
    change p i ^ e i ∣ torusEmbed (singleOneRingHom (M := Λ) (c ^ e i))
    rw [map_pow,map_pow]
    exact pow_dvd_pow_of_dvd hd _
  choose c hn hd using hc
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_⟩
  have ht := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun i _ => hd i)
  rw [Finset.prod_mul_distrib] at ht
  have he : torusEmbed (single (1 : Λ) (∏ i, c i)) =
      ∏ i, torusEmbed (single (1 : Λ) (c i)) := by
    change torusEmbed (singleOneRingHom (M := Λ) (∏ i, c i)) = _
    rw [map_prod,map_prod]
    rfl
  rw [he,mul_left_comm _ a]
  exact mul_dvd_mul hu.dvd ht

variable [NumberField K]

theorem clear_torus_multiplier (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (P Q : R) (c : Polynomial K) (hc : c ≠ 0)
    (hd : torusEmbed Q ∣ torusEmbed (single (1 : Λ) c) * torusEmbed P) :
    ∃ b : Polynomial K, b ≠ 0 ∧ Q ∣ single (1 : Λ) b * P := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨d,y,hy⟩ := torusEmbed_den x
  refine ⟨c * Polynomial.X ^ d,mul_ne_zero hc (pow_ne_zero _ Polynomial.X_ne_zero),y,?_⟩
  have he : single (1 : Λ) (c * Polynomial.X ^ d) =
      single 1 c * clockElement K ι ^ d := by
    change singleOneRingHom (M := Λ) (c * Polynomial.X ^ d) = _
    rw [map_mul,map_pow]
    rfl
  apply torusEmbed_injective g hg χ hχ hinj
  rw [he,mul_right_comm,map_mul,map_mul,hx,map_pow,mul_assoc,hy,map_mul]

end
end Q474.Arithmetic
