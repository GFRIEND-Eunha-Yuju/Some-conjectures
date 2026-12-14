import Q474.Arithmetic.CoeffDegree
import Q474.Decision.TraceCoordinates
import Q474.Decision.SIntegerCriterion
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! A placewise bound for every actual quotient root. This uses unique
products only among pairs of maximizing roots. -/
open Finset OAI.NumberTheory.Transcendence.Arith
namespace Q474.Arithmetic
variable {K Γ : Type*} [Field K] [CommGroup Γ] [UniqueProds Γ]

theorem support_envelope (w : Γ → ℝ) (hw : ∀ x, 0 < w x)
    (hmul : ∀ x y, w (x * y) = w x * w y)
    (G H : MonoidAlgebra (Polynomial K) Γ)
    (x y : Γ) (hx : x ∈ G.coeff.support) (hy : y ∈ H.coeff.support) :
    ∃ z ∈ (G * H).coeff.support, w x * w y ≤ w z := by
  classical
  obtain ⟨a, ha, hA⟩ := exists_max_image G.coeff.support w ⟨x,hx⟩
  obtain ⟨b, hb, hB⟩ := exists_max_image H.coeff.support w ⟨y,hy⟩
  have hs : (G.coeff.support.filter fun i => w i = w a).Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩
  have ht : (H.coeff.support.filter fun i => w i = w b).Nonempty :=
    ⟨b, mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨i, hi, j, hj, hu⟩ := UniqueProds.uniqueMul_of_nonempty hs ht
  obtain ⟨hi', hei⟩ := mem_filter.mp hi
  obtain ⟨hj', hej⟩ := mem_filter.mp hj
  refine ⟨i * j, Finsupp.mem_support_iff.mpr ?_, ?_⟩
  · have he : (G * H).coeff (i * j) =
        ∑ p ∈ (G.coeff.support ×ˢ H.coeff.support).filter (fun p => p.1 * p.2 = i * j),
          G.coeff p.1 * H.coeff p.2 := by
      rw [sum_filter, sum_product]
      exact MonoidAlgebra.coeff_mul G H _
    have hp : (i,j) ∈ (G.coeff.support ×ˢ H.coeff.support).filter
        (fun p => p.1 * p.2 = i * j) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi',hj'⟩,rfl⟩
    rw [he, sum_eq_single_of_mem (i,j) hp]
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hi') (Finsupp.mem_support_iff.mp hj')
    · intro p h hne
      obtain ⟨h', heq⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := mem_product.mp h'
      have hew := congrArg w heq
      rw [hmul, hmul, hei, hej] at hew
      have h₃ : w p.1 = w a := by
        refine (hA _ h₁).eq_of_not_lt fun hlt => ?_
        exact ((mul_lt_mul_of_pos_right hlt (hw p.2)).trans_le
          (mul_le_mul_of_nonneg_left (hB _ h₂) (hw a).le)).ne hew
      rw [h₃] at hew
      have h₄ := mul_left_cancel₀ (hw a).ne' hew
      have hpair := hu (mem_filter.mpr ⟨h₁, h₃⟩) (mem_filter.mpr ⟨h₂, h₄⟩) heq
      exact (hne (Prod.ext hpair.1 hpair.2)).elim
  · rw [hmul, hei, hej]
    exact mul_le_mul (hA _ hx) (hB _ hy) (hw y).le (hw a).le

variable [NumberField K]

theorem quotient_root_bounds (χ : Γ →* Kˣ) (F G H : MonoidAlgebra (Polynomial K) Γ)
    (he : F = G * H) (x : Γ) (hx : x ∈ G.coeff.support)
    (D Y : ℕ) (hd : ∀ z ∈ F.coeff.support, IsIntegral ℤ ((D : K) * ((χ z : K) / (χ x : K))))
    (hy : ∀ z ∈ F.coeff.support, ∀ σ : K →+* ℂ, ‖σ ((χ z : K) / (χ x : K))‖ ≤ (Y : ℝ))
    (y : Γ) (h : y ∈ H.coeff.support) :
    IsIntegral ℤ ((D : K) * (χ y : K)) ∧ ∀ σ : K →+* ℂ, ‖σ (χ y : K)‖ ≤ (Y : ℝ) := by
  subst F
  constructor
  · apply (FinPlace.isIntegral_iff _).mpr
    intro v
    obtain ⟨z,hz,hw⟩ := support_envelope (fun a => v.abv (χ a : K))
      (fun a => v.abv.pos (χ a).ne_zero)
      (fun a b => by rw [map_mul, Units.val_mul, map_mul]) G H x y hx h
    have hh := (FinPlace.isIntegral_iff _).mp (hd z hz) v
    rw [map_mul, map_div₀] at hh
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' (v.abv.pos (χ x).ne_zero)).mpr hw)
      (v.abv.nonneg _)).trans hh
  · intro σ
    obtain ⟨z,hz,hw⟩ := support_envelope (fun a => ‖σ (χ a : K)‖)
      (fun a => norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (χ a).ne_zero))
      (fun a b => by rw [map_mul, Units.val_mul, map_mul, norm_mul]) G H x y hx h
    have hh := hy z hz σ
    rw [map_div₀, norm_div] at hh
    exact ((le_div_iff₀' (norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr
      (χ x).ne_zero))).mpr hw).trans hh

end Q474.Arithmetic
