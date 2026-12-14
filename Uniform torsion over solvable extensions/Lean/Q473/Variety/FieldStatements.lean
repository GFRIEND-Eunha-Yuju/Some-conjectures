import Q473.Main.Claims
import Q473.Variety.Descent

noncomputable section
namespace Q473.Variety
open Q473.Main Q473.Fields

namespace AbelianVariety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (E : IntermediateField K (AlgebraicClosure K))

/-- The torsion subgroup of actual scheme-valued points over the intermediate field. -/
def fieldTorsion : AddSubgroup (A.fieldPoints E) where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  zero_mem' := ⟨1, Nat.zero_lt_one, one_smul _ _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_smul, hy, smul_zero, add_zero, smul_comm, hx, smul_zero]
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩

theorem toGeometric_mem_torsionOver_iff (x : A.fieldPoints E) :
    A.toGeometric E x ∈ torsionOver A E ↔ x ∈ A.fieldTorsion E := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := h.2
    refine ⟨n, hn, A.toGeometric_injective E ?_⟩
    rw [map_nsmul, hx, map_zero]
  · rintro ⟨n, hn, hx⟩
    exact ⟨fun σ hσ => A.smul_toGeometric E σ hσ x,
      n, hn, by rw [← map_nsmul, hx, map_zero]⟩

def fieldTorsionEquiv : ↥(A.fieldTorsion E) ≃+ ↥(torsionOver A E) := by
  let f : ↥(A.fieldTorsion E) →+ ↥(torsionOver A E) :=
    AddMonoidHom.mk' (fun x => ⟨A.toGeometric E x.val,
      (A.toGeometric_mem_torsionOver_iff E x.val).mpr x.property⟩)
      (fun x y => Subtype.ext ((A.toGeometric E).map_add x.val y.val))
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · exact fun x y h => Subtype.ext (A.toGeometric_injective E (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := (A.mem_range_toGeometric_iff E y.val).mpr y.property.1
    have ht : A.toGeometric E x ∈ torsionOver A E := hx.symm ▸ y.property
    exact ⟨⟨x, (A.toGeometric_mem_torsionOver_iff E x).mp ht⟩, Subtype.ext hx⟩

end AbelianVariety

def FieldPrimeClaim (g d : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : A.fieldPoints (solvableClosure K),
        p • x = 0 → x = 0

def FieldCardinalityClaim (g d h : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
    Finite ↥(A.fieldTorsion (solvableLayer K h)) ∧
    Nat.card ↥(A.fieldTorsion (solvableLayer K h)) ≤ C

variable {g d h : ℕ}

theorem fieldPrimeClaim_of_primeClaim (hp : PrimeClaim g d) : FieldPrimeClaim g d := by
  obtain ⟨S, hs, bound⟩ := hp
  refine ⟨S, hs, ?_⟩
  intro K _ _ A hg hd hc p prime hnot x hx
  apply A.toGeometric_injective (solvableClosure K)
  rw [map_zero]
  apply bound K A hg hd hc p prime hnot
  · exact (A.toGeometric_mem_torsionOver_iff _ x).mpr ⟨p, prime.pos, hx⟩
  · rw [← map_nsmul, hx, map_zero]

theorem fieldCardinalityClaim_of_cardinalityClaim (hb : CardinalityClaim g d h) :
    FieldCardinalityClaim g d h := by
  obtain ⟨C, bound⟩ := hb
  refine ⟨C, ?_⟩
  intro K _ _ A hg hd hc
  obtain ⟨hf, hcard⟩ := bound K A hg hd hc
  let e := A.fieldTorsionEquiv (solvableLayer K h)
  exact ⟨Finite.of_injective e e.injective, (Nat.card_congr e.toEquiv).trans_le hcard⟩

theorem field_claims_of_bounds (hc : ComplexComparison g d)
    (hb : ∃ B, Supported g d B)
    (depth : ∀ h p : ℕ, p.Prime → ∃ e, Primary g d p h e) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  obtain ⟨hp, ht⟩ := two_claims_of_bounds hc hb depth
  exact ⟨fieldPrimeClaim_of_primeClaim hp, fun h => fieldCardinalityClaim_of_cardinalityClaim (ht h)⟩

end Q473.Variety
