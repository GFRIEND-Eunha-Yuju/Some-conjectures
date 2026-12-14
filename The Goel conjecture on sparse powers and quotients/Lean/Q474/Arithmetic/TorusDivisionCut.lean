import Q474.Arithmetic.QuotientGuard
import Q474.Arithmetic.TorusMultiplier
import Q474.Arithmetic.PrimitiveCancel
import Q474.Arithmetic.LaurentRows
import Q474.Arithmetic.TorusNonzeroCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
local notation "L" => AddMonoidAlgebra K (Option ι → ℤ)
local notation "Λ" => Multiplicative (ι → ℤ)

def TorusDivisionCut (g : ι → K) (hg : ∀ i, g i ≠ 0) (z : 𝓞 K) (x y : L) (B : ℕ) : Prop :=
  ∀ m : ℕ, B < m →
    let ev := torusEvaluation (orbitTuple g hg m)
    ev y ≠ 0 ∧ (ev x / ev y ∈ (placeSupport z).integer K →
      ∃ c : Polynomial K, c ≠ 0 ∧ y ∣ torusEmbed (MonoidAlgebra.single (1 : Λ) c) * x)

set_option maxHeartbeats 2400000 in
theorem divisionCut_of_torus (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (z : 𝓞 K) (x y a u : L) (ha : IsUnit a) (hu : IsUnit u)
    (p : Fin n → L) (hp : ∀ i, Prime (p i)) (f e : Fin n → ℕ)
    (hx : x = a * ∏ i, p i ^ f i) (hy : y = u * ∏ i, p i ^ e i)
    (H B N : ℕ) (hH : QuotientGuard g hg z a u H) (hB : TorusPrimeCut g hg p H B)
    (hN : ∀ m : ℕ, N < m → torusEvaluation (orbitTuple g hg m) (∏ i, p i) ≠ 0) :
    TorusDivisionCut g hg z x y (max B N) := by
  intro m hm
  let ev := torusEvaluation (orbitTuple g hg m)
  have hn : ∀ i, ev (p i) ≠ 0 := by
    have h := hN m ((max_lt_iff.mp hm).2)
    rw [map_prod] at h
    exact fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hav := (ha.map ev).ne_zero
  have huv := (hu.map ev).ne_zero
  dsimp only
  rw [hx,hy]
  constructor
  · rw [map_mul,map_prod]
    exact mul_ne_zero huv (Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (hn i))
  intro h
  apply torus_multiplier_of_no_excess p hp f e a u hu
  intro i hi
  by_contra! hlt
  obtain ⟨v,hv,hmv,h1,h0⟩ := hB m (max_lt_iff.mp hm).1 i hi
  obtain ⟨hs,hv'⟩ := hH.2 v hv
  obtain ⟨hva,hvu⟩ := hv' m (Nat.zero_lt_of_lt hm) hmv
  have ht := Counter.placeOrder_nonneg_of_mem_integer h v hs
  simp only [map_mul,map_prod,map_pow] at ht
  exact ((Counter.placeOrder v K).quotient_negative hav huv hva hvu
    (fun j => ev (p j)) f e hn i h1 h0 hlt).not_ge ht

end
end Q474.Arithmetic
