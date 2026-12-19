import WholeAtlasAction
import PositiveInvariantSmooth

/-! # The smooth open of an atlas node over a perfect field

`Positive.action_smooth` is stated over `ℂ`. We use the same local argument
as `PositiveInvariantSmooth` over a perfect field, keeping the given action
morphism. The étaleness and open restriction steps are field independent.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

section Local
open IsLocalRing

private theorem jets_span_iff {R ι : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (x : ι → maximalIdeal R) :
    Submodule.span (ResidueField R) (Set.range fun i ↦ jet R (x i)) = ⊤ ↔
      Ideal.span (Set.range fun i ↦ (x i).val) = maximalIdeal R := by
  have h := CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range x)
  rw [← Set.range_comp] at h
  exact h.trans (Submodule.span_range_subtype_eq_top_iff (maximalIdeal R)
    (s := fun i ↦ (x i).val) (fun i ↦ (x i).property))

/-- Extract a cotangent basis upstairs from images of elements downstairs.
Faithful flatness reflects generation of the maximal ideal. -/
private theorem embeddingDim_le_of_map (R A : Type) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra R A] [Module.FaithfullyFlat R A]
    (hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A) :
    embeddingDim R ≤ embeddingDim A := by
  classical
  let y : maximalIdeal R → maximalIdeal A := fun x ↦
    ⟨algebraMap R A x.val, hm ▸ Ideal.mem_map_of_mem (algebraMap R A) x.property⟩
  have span_iff {ι : Type} (x : ι → maximalIdeal R) :
      Submodule.span (ResidueField A) (Set.range fun i ↦ jet A (y (x i))) = ⊤ ↔
        Ideal.span (Set.range fun i ↦ (x i).val) = maximalIdeal R := by
    have e : (Ideal.span (Set.range fun i ↦ (x i).val)).map (algebraMap R A) =
        Ideal.span (Set.range fun i ↦ (y (x i)).val) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [jets_span_iff (fun i ↦ y (x i)), ← e, ← hm,
      (Ideal.map_injective_of_faithfullyFlat (B := A)).eq_iff]
  have hy : Submodule.span (ResidueField A) (Set.range fun i ↦ jet A (y i)) = ⊤ := by
    apply (span_iff id).mpr
    change Ideal.span (Set.range (Subtype.val : maximalIdeal R → R)) = maximalIdeal R
    rw [Subtype.range_coe, Ideal.span_eq]
  obtain ⟨ι, x, _, hs, hl⟩ := exists_linearIndependent' (ResidueField A) (fun i ↦ jet A (y i))
  have : Finite ι := hl.finite
  let _ := Fintype.ofFinite ι
  have hx := (jets_span_iff x).mpr ((span_iff x).mp (hs.trans hy))
  exact (finrank_le_of_span_eq_top hx).trans hl.fintype_card_le_finrank

private theorem regular_of_etale_stalk (R A : Type) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] [Module.Flat R A]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A] : IsRegularLocalRing R := by
  have : Module.FaithfullyFlat R A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hf : IsField (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
    Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
  let _ := hf.toField
  have hh := height_map_eq_add (R := R) (S := A)
  rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.height_eq_zero_iff_eq_bot.mpr rfl,
    add_zero] at hh
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  rw [← hh, (regular_iff A).mp inferInstance]
  exact Nat.cast_le.mpr (embeddingDim_le_of_map R A hm)

end Local

variable {F : Type} [Field F] [PerfectField F] {X Z S : Scheme.{0}}

/-- The smooth locus over a perfect field pulls back along étale maps. -/
theorem etale_smooth_preimage_of_perfectField (f : X ⟶ Z) [Etale f]
    (π : Z ⟶ Sp F) [LocallyOfFiniteType π] :
    f ⁻¹ᵁ π.smoothLocus = (f ≫ π).smoothLocus := by
  ext x
  change f x ∈ π.smoothLocus ↔ x ∈ (f ≫ π).smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
  constructor
  · intro hx
    have hp : π.SmoothAt (f x) := ⟨π.fpAt _, hx⟩
    exact ((f.smoothAt x).comp hp).formal
  · intro hx
    have hp : (f ≫ π).SmoothAt x := ⟨(f ≫ π).fpAt _, hx⟩
    have := hp.isRegularLocalRing
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have : IsNoetherianRing (Z.Os (f x)) :=
      inferInstanceAs (IsNoetherianRing (Z.presheaf.stalk (f x)))
    let _ := (f.mapOs x).toAlgebra
    have : Module.Flat (Z.Os (f x)) (X.Os x) := Flat.stalkMap f x
    have : IsLocalHom (algebraMap (Z.Os (f x)) (X.Os x)) :=
      inferInstanceAs (IsLocalHom (f.mapOs x))
    have : Algebra.EssFiniteType (Z.Os (f x)) (X.Os x) := (f.fpAt x).essFiniteType
    have : Algebra.FormallyUnramified (Z.Os (f x)) (X.Os x) := FormallyUnramified.stalkMap f x
    have hs : π.SmoothAt (f x) := Scheme.Hom.smoothAt_iff_regular.mpr
      (regular_of_etale_stalk (Z.Os (f x)) (X.Os x))
    exact hs.formal

namespace AtlasAction

variable {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp F} [LocallyOfFiniteType π]
  (A : AtlasAction D a π) [Mono (prod.lift π a)]

include A

/-- Restrict the given node action using the two étale maps from the arrow scheme. -/
theorem hasAction_smoothLocus :
    HasAction D (π.smoothLocus.ι ≫ a) (π.smoothLocus.ι ≫ π) := by
  have : Etale A.act := action_etale_of_eq (D := D) A.act A.over A.source
  apply action_on_invariant_open (D := D) A.act A.over A.source
  rw [etale_smooth_preimage_of_perfectField A.act π,
    etale_smooth_preimage_of_perfectField (pullback.snd D.t a) π]
  simp only [A.over]

/-- Dense smooth open with the action needed for relative normalization. -/
theorem smooth_open_data [AlgebraicGeometry.IsReduced Z] :
    ∃ O : Z.Opens, O = π.smoothLocus ∧ IsDominant O.ι ∧ Smooth (O.ι ≫ π) ∧
      QuasiCompact O.ι ∧ HasAction D (O.ι ≫ a) (O.ι ≫ π) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨π.smoothLocus, rfl, ?_, ?_, inferInstance, A.hasAction_smoothLocus⟩
  · constructor
    unfold DenseRange
    rw [π.smoothLocus.range_ι]
    exact π.dense_smoothLocus_of_perfectField
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property

end AtlasAction

#print axioms etale_smooth_preimage_of_perfectField
#print axioms AtlasAction.hasAction_smoothLocus
#print axioms AtlasAction.smooth_open_data

end Positive.Whole
