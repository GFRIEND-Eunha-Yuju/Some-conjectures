import Q472.Arithmetic.AlgebraicBound
import Q472.Arithmetic.IntegralBound
import Q472.Arithmetic.HeightLower
import Q472.Arithmetic.LargePlace
import Q472.Arithmetic.NormGap

/-!
# Algebraic certificates for upper and lower height bounds

Integer annihilators may be reducible. A common coefficient limit N
suffices for all conjugates, so the integer calculation never has to find
which conjugate is outside the unit circle. For inverse moduli we use the
field convention that the inverse of zero is zero.
-/

namespace Q472.Arithmetic.Certificates

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def Annihilator (N : ℕ) (z : ℂ) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ (∀ k, (f.coeff k).natAbs ≤ N) ∧
    f.eval₂ (Int.castRingHom ℂ) z = 0

theorem norm_le {N : ℕ} {z : ℂ} (h : Annihilator N z) :
    ‖z‖ ≤ ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨f, hf, hc, he⟩ := h
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact (AlgebraicBound.norm_lt f z N hf hc he).le

def Upper (N : ℕ) (x : K) : Prop :=
  ∃ (n : ℕ) (y : 𝓞 K), 0 < n ∧ n ≤ N + 1 ∧ (n : K) * x = (y : K) ∧
    ∀ σ : K →+* ℂ, Annihilator N (σ (y : K))

def Lower (N : ℕ) (x : Kˣ) : Prop :=
  ∀ σ : K →+* ℂ, Annihilator N ((σ (x : K) * star (σ (x : K)) - 1)⁻¹)

def heightLimit (N w : ℕ) : ℕ := w * (2 * (N + 1) + 2)
def reciprocalLimit (N w : ℕ) : ℕ := w * (3 * (N + 1) + 1)

theorem upper {N w : ℕ} {x : K} (hw : _root_.Height.totalWeight K ≤ w)
    (h : Upper N x) : _root_.Height.logHeight₁ x ≤ (heightLimit N w : ℝ) := by
  obtain ⟨n, y, hn, hnB, he, hall⟩ := h
  exact IntegralBound.height_le x y n (N + 1) w hw hn hnB he
    (fun σ => norm_le (hall σ))

theorem lower {N w : ℕ} {x : Kˣ} (hw : Module.finrank ℚ K ≤ w)
    (hx : ¬ IsOfFinOrder x) (h : Lower N x) :
    1 / (reciprocalLimit N w : ℝ) ≤ Height.NumberField.height x := by
  refine HeightLower.height_ge x (3 * (N + 1)) w (by positivity) hw ?_
  rcases LargePlace.exists_large x hx with hv | ⟨σ, hσ⟩
  · exact Or.inl hv
  · obtain ⟨f, hf, hc, he⟩ := h σ
    exact Or.inr ⟨σ, Or.inl (NormGap.gap (σ (x : K)) N hσ f hf hc he)⟩

end Q472.Arithmetic.Certificates
