import TestSeven54Witness

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections

/-! # The two deleted places of the actual rational subfield of ℂ -/

abbrev K₀ : IntermediateField ℚ ℂ := ⊥

def rational : K₀ ≃+* ℚ := (IntermediateField.botEquiv ℚ ℂ).toRingEquiv

def integers : 𝓞 K₀ ≃+* ℤ := (RingOfIntegers.mapRingEquiv rational).trans Rat.ringOfIntegersEquiv

def embedding : K₀ →+* ℂ := K₀.subtype

theorem embedding_eq : embedding = (algebraMap ℚ ℂ).comp rational.toRingHom := by
  ext x
  obtain ⟨q,rfl⟩ := (IntermediateField.botEquiv ℚ ℂ).symm.surjective x
  change algebraMap ℚ ℂ q = algebraMap ℚ ℂ ((IntermediateField.botEquiv ℚ ℂ) _)
  rw [AlgEquiv.apply_symm_apply]

private def primePlace (a : 𝓞 K₀) (ha : Prime a) : FinPlace K₀ :=
  ⟨Ideal.span {a}, (Ideal.span_singleton_prime ha.ne_zero).mpr ha,
    fun h ↦ ha.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩

def v₂ : FinPlace K₀ := primePlace 2 (by
  apply (MulEquiv.prime_iff integers.toMulEquiv).mp
  change Prime (integers 2)
  rw [map_ofNat]; exact Int.prime_two)

def v₃ : FinPlace K₀ := primePlace 3 (by
  apply (MulEquiv.prime_iff integers.toMulEquiv).mp
  change Prime (integers 3)
  rw [map_ofNat]; exact Int.prime_three)

theorem places_ne : v₂ ≠ v₃ := by
  intro h
  have he : Ideal.span {(2 : 𝓞 K₀)} = Ideal.span {3} := congrArg (·.asIdeal) h
  have hd : (2 : 𝓞 K₀) ∣ 3 := Ideal.mem_span_singleton.mp (he.symm ▸
    (Ideal.subset_span (Set.mem_singleton (3 : 𝓞 K₀))))
  have := map_dvd integers hd
  rw [map_ofNat, map_ofNat] at this
  norm_num at this

def excluded : Finset (FinPlace K₀) := {v₂,v₃}
def rows : List (List (𝓞 K₀)) := [[2],[3]]

private theorem singleton_ideal (a : 𝓞 K₀) : rowIdeal [a] = Ideal.span {a} := by
  unfold rowIdeal
  congr 1
  ext; simp

/-- The rows are generators of the two distinct prime ideals, not just a list
whose common vanishing set happens to agree with the exceptional set. -/
theorem presentation : Presents excluded rows := by
  let g : FinPlace K₀ → List (𝓞 K₀) := fun v ↦ if v = v₂ then [2] else [3]
  have h₂ : g v₂ = [2] := by simp [g]
  have h₃ : g v₃ = [3] := by simp [g,places_ne.symm]
  refine ⟨g, ?_, ?_⟩
  · intro v hv
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · rw [h₂, singleton_ideal]; rfl
    · rw [h₃, singleton_ideal]; rfl
  · have h : v₂ ∉ ({v₃} : Finset (FinPlace K₀)) := by simp [places_ne]
    simpa [rows, excluded, h₂,h₃] using ((Finset.toList_insert h).map g).symm

theorem product_rows : products rows = [6] := by norm_num [rows,products]

abbrev baseOpen := placeOpen K₀ (products rows)
abbrev base := baseOpen.toScheme

theorem base_mem (x : PrimeSpectrum (𝓞 K₀)) : x ∈ baseOpen ↔ 6 ∉ x.asIdeal := by
  change ¬ ({a | a ∈ products rows} : Set (𝓞 K₀)) ⊆ x.asIdeal ↔ _
  simp [product_rows,Set.subset_def]

end Q478.TheoremSeven.Seven55
end
