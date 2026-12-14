import Mathlib

/-! A subalgebra containing field generators recovers the function field
by passage to its field of fractions. -/

namespace Q476.GeomGenericDegree

variable {L E R σ : Type*} [Field L] [Field E] [Algebra L E]
  [CommRing R] [Algebra L R]

theorem fraction (S : Subalgebra L E) (h : IntermediateField.adjoin L (S : Set E) = ⊤) :
    IsFractionRing S E := by
  have hf : FaithfulSMul S E :=
    (faithfulSMul_iff_algebraMap_injective S E).mpr (fun _ _ e => Subtype.ext e)
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin L (S : Set E) := by rw [h]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have hs : Algebra.adjoin L (S : Set E) ≤ S := Algebra.adjoin_le (fun _ hx => hx)
  exact ⟨⟨a, hs ha⟩, ⟨b, hs hb⟩, hab⟩

private theorem trdeg_fraction (K D F : Type*) [Field K] [CommRing D] [IsDomain D]
    [Field F] [Algebra K D] [Algebra D F] [Algebra K F] [IsScalarTower K D F]
    [IsFractionRing D F] (h : Algebra.trdeg K F = 2) : Algebra.trdeg K D = 2 := by
  have hbase : FaithfulSMul K D :=
    (faithfulSMul_iff_algebraMap_injective K D).mpr (algebraMap K D).injective
  have hfield : FaithfulSMul D F :=
    (faithfulSMul_iff_algebraMap_injective D F).mpr (IsFractionRing.injective D F)
  have : Algebra.IsAlgebraic D F := IsLocalization.isAlgebraic F (nonZeroDivisors D)
  have hz : Algebra.trdeg D F = 0 := trdeg_eq_zero
  have e := lift_trdeg_add_eq K D F
  rw [hz, Cardinal.lift_zero, add_zero, h, Cardinal.lift_ofNat] at e
  exact Cardinal.lift_eq_ofNat_iff.mp e

theorem trdeg_two (η : R →ₐ[L] E) (hη : Function.Injective η)
    (f : σ → E) (hf : ∀ i, f i ∈ η.range)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (hE : Algebra.trdeg L E = 2) : Algebra.trdeg L R = 2 := by
  have htop : IntermediateField.adjoin L (η.range : Set E) = ⊤ := by
    apply top_le_iff.mp
    rw [← generates]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin L _ (hf i)
  have : IsFractionRing η.range E := fraction η.range htop
  have he := (AlgEquiv.ofInjective η hη).lift_trdeg_eq
  rw [trdeg_fraction L η.range E hE, Cardinal.lift_ofNat] at he
  exact Cardinal.lift_eq_ofNat_iff.mp he

end Q476.GeomGenericDegree
