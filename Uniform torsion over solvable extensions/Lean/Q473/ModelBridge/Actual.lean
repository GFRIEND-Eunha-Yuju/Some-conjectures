import Q473.ModelBridge.GeometricFactors
import Q473.ModelBridge.EndActionGeometry
import Q473.Main.Family

/-! The actual geometric endomorphism rings of the family in the theorem. -/
noncomputable section
namespace Q473.ModelBridge

open Q473.Variety Q473.Main

variable {g d : ℕ}

abbrev MemberOrder (i : Member g d) := ↥(geometricEndRing i.variety)

theorem member_regular {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ))
    (decomp : ∀ i, SplitHomology i.variety
      (fun a : MemberOrder i => matrixAction (ρ i) (b i) a)) :
    ∀ i, RegularGenerators (fun a : MemberOrder i => matrixAction (ρ i) (b i) a) :=
  fun i => (decomp i).regular i.nonCM

/-- The subring of geometric maps commuting with the fixing subgroup.
The pointwise definition is convenient for descent through finite fields
of definition inside the chosen algebraic closure. -/
def fixedEndRing {K : Type} [Field K] (A : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) : Subring (AddMonoid.End A.Points) where
  carrier := {f | f ∈ geometricEndRing A ∧ ∀ σ ∈ F.fixingSubgroup, ∀ x : A.Points,
    f ((show Field.absoluteGaloisGroup K from σ) • x) =
      (show Field.absoluteGaloisGroup K from σ) • f x}
  zero_mem' := by
    refine ⟨(geometricEndRing A).zero_mem, ?_⟩
    intro σ _ x
    exact (smul_zero (show Field.absoluteGaloisGroup K from σ)).symm
  one_mem' := ⟨(geometricEndRing A).one_mem, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f h ⟨hf, h₁⟩ ⟨hh, h₂⟩
    refine ⟨(geometricEndRing A).add_mem hf hh, ?_⟩
    intro σ hσ x
    let τ : Field.absoluteGaloisGroup K := σ
    change f (τ • x) + h (τ • x) = τ • (f x + h x)
    exact (congrArg₂ (· + ·) (h₁ σ hσ x) (h₂ σ hσ x)).trans (smul_add τ (f x) (h x)).symm
  neg_mem' := by
    rintro f ⟨hf, h₁⟩
    refine ⟨(geometricEndRing A).neg_mem hf, ?_⟩
    intro σ hσ x
    let τ : Field.absoluteGaloisGroup K := σ
    change -(f (τ • x)) = τ • (-f x)
    exact (congrArg Neg.neg (h₁ σ hσ x)).trans (smul_neg τ (f x)).symm
  mul_mem' := by
    rintro f h ⟨hf, h₁⟩ ⟨hh, h₂⟩
    refine ⟨(geometricEndRing A).mul_mem hf hh, ?_⟩
    intro σ hσ x
    let τ : Field.absoluteGaloisGroup K := σ
    change f (h (τ • x)) = τ • f (h x)
    exact (congrArg f (h₂ σ hσ x)).trans (h₁ σ hσ (h x))

end Q473.ModelBridge
