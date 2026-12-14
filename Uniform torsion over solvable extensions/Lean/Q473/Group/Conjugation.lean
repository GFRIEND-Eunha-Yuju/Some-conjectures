import Mathlib
import Q473.Group.Weights

/-! # Bounding the central quotient by conjugation weights -/

namespace Q473.GroupTheory

open Subgroup
open scoped commutatorElement

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

/-- Distinct cosets yield distinct tables of commutators. -/
theorem commutator_table_injective (N : Subgroup G)
    (hcentralizer : centralizer (N : Set G) = center G) :
    Function.Injective (fun q : N ⧸ (center G).subgroupOf N =>
      fun n : N => ⁅(n : G), (q.out : G)⁆) := by
  intro x y hxy
  have h : (x.out : G)⁻¹ * (y.out : G) ∈ center G := by
    apply hcentralizer.le
    apply mem_centralizer_iff.mpr
    intro n hn
    have hcomm : ⁅n⁻¹, (x.out : G)⁆ = ⁅n⁻¹, (y.out : G)⁆ :=
      congrFun hxy ⟨n⁻¹, N.inv_mem hn⟩
    simp only [commutatorElement_def, inv_inv, mul_assoc] at hcomm
    have heq := mul_left_cancel hcomm
    calc
      n * ((x.out : G)⁻¹ * (y.out : G)) =
          (x.out : G)⁻¹ * ((x.out : G) * (n * (x.out : G)⁻¹)) * (y.out : G) := by group
      _ = (x.out : G)⁻¹ * (y.out : G) * n := by rw [heq]; group
  have hout : (QuotientGroup.mk x.out : N ⧸ (center G).subgroupOf N) =
      QuotientGroup.mk y.out := QuotientGroup.eq.mpr h
  simpa only [QuotientGroup.out_eq'] using hout

/-- Conjugation on the full endomorphism space. -/
def endConjugation (ρ : G →* Module.End K V) (g : G) :
    Module.End K (Module.End K V) where
  toFun f := ρ g * f * ρ g⁻¹
  map_add' f f' := by rw [mul_add, add_mul]
  map_smul' a f := by
    change ρ g * (a • f) * ρ g⁻¹ = a • (ρ g * f * ρ g⁻¹)
    rw [mul_smul_comm, smul_mul_assoc]

/-- Representatives modulo the center yield distinct joint weights in
the endomorphism space when commutators are scalar. -/
theorem finite_central_quotient_and_relIndex_le_sq [FiniteDimensional K V] [Nontrivial V]
    (N : Subgroup G) (hcomm : ⁅N, N⁆ ≤ center G)
    (hcentralizer : centralizer (N : Set G) = center G)
    (ρ : G →* Module.End K V) (χ : center G →* K) (hχ : Function.Injective χ)
    (hscalar : ∀ z : center G, ρ z = χ z • (1 : Module.End K V)) :
    Finite (N ⧸ (center G).subgroupOf N) ∧
    (center G).relIndex N ≤ (Module.finrank K V) ^ 2 := by
  classical
  let weight (q : N ⧸ (center G).subgroupOf N) (n : N) : K :=
    χ ⟨⁅(n : G), (q.out : G)⁆, hcomm (commutator_mem_commutator n.property q.out.property)⟩
  have hinj : Function.Injective weight := by
    intro x y heq
    apply commutator_table_injective N hcentralizer
    funext n
    exact congrArg Subtype.val (hχ (congrFun heq n))
  have hne : ∀ q : N ⧸ (center G).subgroupOf N, ρ (q.out : G) ≠ 0 := by
    intro q hzero
    have hone : ρ (q.out : G) * ρ (q.out : G)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [hzero, zero_mul] at hone
    exact zero_ne_one hone
  have heigen (n : N) (q : N ⧸ (center G).subgroupOf N) :
      endConjugation ρ n (ρ (q.out : G)) = weight q n • ρ (q.out : G) := by
    change ρ (n : G) * ρ (q.out : G) * ρ (n : G)⁻¹ = _
    rw [← map_mul, ← map_mul]
    have heq : (n : G) * (q.out : G) * (n : G)⁻¹ =
        ⁅(n : G), (q.out : G)⁆ * (q.out : G) := by
      rw [commutatorElement_def, inv_mul_cancel_right]
    rw [heq, map_mul]
    have hz : ρ ⁅(n : G), (q.out : G)⁆ = weight q n • (1 : Module.End K V) :=
      hscalar ⟨_, hcomm (commutator_mem_commutator n.property q.out.property)⟩
    rw [hz, smul_mul_assoc, one_mul]
  have hind := linearIndependent_of_joint_eigenvectors
    (fun n : N => endConjugation ρ n) weight
    (fun q : N ⧸ (center G).subgroupOf N => ρ (q.out : G)) hinj hne heigen
  letI := hind.finite
  letI := Fintype.ofFinite (N ⧸ (center G).subgroupOf N)
  refine ⟨hind.finite, ?_⟩
  have hcard := hind.fintype_card_le_finrank
  change Nat.card (N ⧸ (center G).subgroupOf N) ≤ _
  rw [Nat.card_eq_fintype_card, sq]
  change _ ≤ Module.finrank K (V →ₗ[K] V) at hcard
  rw [Module.finrank_linearMap] at hcard
  exact hcard

theorem central_relIndex_le_finrank_sq [FiniteDimensional K V] [Nontrivial V]
    (N : Subgroup G) (hcomm : ⁅N, N⁆ ≤ center G)
    (hcentralizer : centralizer (N : Set G) = center G)
    (ρ : G →* Module.End K V) (χ : center G →* K) (hχ : Function.Injective χ)
    (hscalar : ∀ z : center G, ρ z = χ z • (1 : Module.End K V)) :
    (center G).relIndex N ≤ (Module.finrank K V) ^ 2 :=
  (finite_central_quotient_and_relIndex_le_sq N hcomm hcentralizer ρ χ hχ hscalar).2

end Q473.GroupTheory
