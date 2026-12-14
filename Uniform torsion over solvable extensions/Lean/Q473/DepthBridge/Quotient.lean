import Q473.Limit.IsogenyInput
import Q473.ModelBridge.Coordinates
import Q473.ModelBridge.IsogenyJZ

/-! Quotient maps and product endomorphisms before choosing a small isogeny. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge

variable {p : ℕ} [Fact p.Prime] {N I R H : Type} [Fintype N] [DecidableEq N]
  [Fintype I] [Ring R] [AddCommGroup H]

def CornerQuotient (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (N → ℤ))
    (S : Set ↥(padicLattice p (I × N))) (k m : ℕ) (T : Type) [Ring T] : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module T M) (e q q' : T)
    (F D : T → Module.End ℤ_[p] (I × N → ℤ_[p])),
    CornerPair e q q' (p ^ k) ∧
    (∀ n : ℕ, 0 < n →
      {z : M | e • z = z ∧ n • z = 0}.Finite ∧
      {z : M | e • z = z ∧ n • z = 0}.ncard ≤ n ^ (2 * m)) ∧
    (∀ (n : ℕ) (x y : T), CornerPair e x y n →
      (∀ u, D y (F x u) = n • u) ∧ (∀ u, F x (D y u) = n • u)) ∧
    (∀ u, torsionReduction (p ^ k) (F q)
      ((multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p ^ k)).mkQ u) = 0 ↔
      padicLatticeEquiv p (I × N) u ∈ S) ∧
    (∀ (n : ℕ) (x y : T), 0 < n → CornerPair e x y n →
      ∃ a : ℕ, Nat.card ((I × N → ℤ_[p]) ⧸ LinearMap.range (F x)) = p ^ a ∧
        p ^ a ∣ {z : M | e • z = z ∧ x • z = 0}.ncard) ∧
    (∀ (n : ℕ) (x y : T), 0 < n → CornerPair e x y n →
      ∃ f : I → I → R, ∀ u i a, D q' (F x u) (i, a) =
        ∑ z : I × N, (matrixAction ρ b (f i z.1) a z.2 : ℤ_[p]) * u z)

theorem CornerQuotient.toIsogenyData [Module.Free ℤ R] [Module.Finite ℤ R]
    {ρ : R →+* Module.End ℤ H} {b : H ≃ₗ[ℤ] (N → ℤ)}
    {S : Set ↥(padicLattice p (I × N))} {k m B : ℕ} {T : Type} [Ring T]
    (hqdata : CornerQuotient ρ b S k m T) (hB : BoundedCorners T B) :
    HasIsogenyData (fun s => matrixAction ρ b (Module.finBasis ℤ R s)) S k (B ^ (2 * m)) := by
  obtain ⟨M, hM, hTM, e, q, q', F, D, hq, htors, hcomp, hk, hdegree, hblocks⟩ := hqdata
  letI : AddCommGroup M := hM
  letI : Module T M := hTM
  obtain ⟨n, x, y, hn, _, hxy, hfinite, hcard⟩ := bounded_corner_kernel
    (hB e ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, q, q', hq⟩) M htors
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
  obtain ⟨hl, hr⟩ := hcomp (p ^ k) q q' hq
  obtain ⟨c, hc⟩ := matrixAction_integralBlockAction ℤ_[p] ρ b f
  refine ⟨F q, D q', F x, a, c, hl, hr, ha, (Nat.le_of_dvd hpos hd).trans hcard, hk, ?_⟩
  intro u
  funext z
  exact (hc u z).trans (hf u z.1 z.2).symm

end Q473.DepthBridge
