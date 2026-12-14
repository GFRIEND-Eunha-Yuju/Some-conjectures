import Q473.PrimeBridge.Catalog
import Q473.ModelBridge.Isogeny

/-! The degree budget in the prime argument is deduced from integral corners. -/
namespace Q473.PrimeBridge

open Q473.Rank Q473.ModelBridge

variable {p : ℕ} [Fact p.Prime] {N I R H : Type} [Fintype N] [DecidableEq N]
  [Fintype I] [Ring R] [AddCommGroup H]

theorem geometricQuotient_of_boundedCorners
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (N → ℤ))
    (W : Submodule (ZMod p) (I × N → ZMod p))
    {T M : Type} [Ring T] [AddCommGroup M] [Module T M]
    {B m : ℕ} (hB : BoundedCorners T B)
    (e q q' : T) (hq : CornerPair e q q' p)
    (htors : ∀ n : ℕ, 0 < n →
      {z : M | e • z = z ∧ n • z = 0}.Finite ∧
      {z : M | e • z = z ∧ n • z = 0}.ncard ≤ n ^ (2 * m))
    (F D : T → Module.End ℤ_[p] (I × N → ℤ_[p]))
    (hcomp : ∀ (n : ℕ) (x y : T), CornerPair e x y n →
      (∀ u, D y (F x u) = n • u) ∧ (∀ u, F x (D y u) = n • u))
    (hk : ∀ u, torsionReduction (p ^ 1) (F q)
      ((multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p ^ 1)).mkQ u) = 0 ↔
      (fun i => PadicInt.toZMod (u i)) ∈ W)
    (hdegree : ∀ (n : ℕ) (x y : T), 0 < n → CornerPair e x y n →
      ∃ a : ℕ, Nat.card ((I × N → ℤ_[p]) ⧸ LinearMap.range (F x)) = p ^ a ∧
        p ^ a ∣ {z : M | e • z = z ∧ x • z = 0}.ncard)
    (hblocks : ∀ (n : ℕ) (x y : T), 0 < n → CornerPair e x y n →
      ∃ f : I → I → R, ∀ u i a, D q' (F x u) (i, a) =
        ∑ z : I × N, (matrixAction ρ b (f i z.1) a z.2 : ℤ_[p]) * u z) :
    GeometricQuotient ρ b (B ^ (2 * m)) W := by
  obtain ⟨n, x, y, hn, _, hxy, hfinite, hcard⟩ := bounded_corner_kernel
    (hB e ⟨p, (Fact.out : p.Prime).pos, q, q', hq⟩) M htors
  obtain ⟨a, ha, hd⟩ := hdegree n x y hn hxy
  obtain ⟨f, hf⟩ := hblocks n x y hn hxy
  have hsub : ({0} : Set M) ⊆ {z : M | e • z = z ∧ x • z = 0} := by
    intro z hz
    have hz' : z = 0 := hz
    rw [hz']
    exact ⟨smul_zero e, smul_zero x⟩
  have hpos : 0 < {z : M | e • z = z ∧ x • z = 0}.ncard := by
    have hle := Set.ncard_le_ncard hsub hfinite
    rw [Set.ncard_singleton] at hle
    exact hle
  obtain ⟨hl, hr⟩ := hcomp p q q' hq
  refine ⟨F q, D q', F x, a, f, ?_, ?_, ha, (Nat.le_of_dvd hpos hd).trans hcard, hk, hf⟩
  · simpa only [pow_one] using hl
  · simpa only [pow_one] using hr

end Q473.PrimeBridge
