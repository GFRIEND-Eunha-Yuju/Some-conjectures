import PositiveActionEtale
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

variable {S W Y : Scheme.{0}} {D : Atlas S} {a : W ⟶ D.U} {π : W ⟶ Y}

theorem action_on_invariant_open (h : pullback D.t a ⟶ W)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (U : W.Opens) (hu : h ⁻¹ᵁ U = pullback.snd D.t a ⁻¹ᵁ U) :
    HasAction D (U.ι ≫ a) (U.ι ≫ π) := by
  let u : pullback D.t (U.ι ≫ a) ⟶ pullback D.t a :=
    pullback.lift (pullback.fst D.t (U.ι ≫ a)) (pullback.snd D.t (U.ι ≫ a) ≫ U.ι)
      (by rw [Category.assoc, pullback.condition])
  have us : u ≫ pullback.snd D.t a = pullback.snd D.t (U.ι ≫ a) ≫ U.ι := by
    unfold u
    rw [pullback.lift_snd]
  have hr : Set.range (u ≫ h) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    change u x ∈ h ⁻¹ᵁ U
    rw [hu]
    change (u ≫ pullback.snd D.t a) x ∈ U
    rw [us]
    exact (pullback.snd D.t (U.ι ≫ a) x).property
  refine ⟨IsOpenImmersion.lift U.ι (u ≫ h) hr, ?_, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hπ,
      ← Category.assoc, us, Category.assoc]
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, ha,
      ← Category.assoc]
    unfold u
    rw [pullback.lift_fst]

open IsLocalRing

private theorem jet_span_iff {R ι : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (x : ι → maximalIdeal R) :
    Submodule.span (ResidueField R) (Set.range fun i => jet R (x i)) = ⊤ ↔
      Ideal.span (Set.range fun i => (x i).val) = maximalIdeal R := by
  have h := CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range x)
  rw [← Set.range_comp] at h
  exact h.trans (Submodule.span_range_subtype_eq_top_iff (maximalIdeal R)
    (s := fun i => (x i).val) (fun i => (x i).property))

private theorem embedding_dim_descent (R A : Type) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra R A] [Module.FaithfullyFlat R A]
    (hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A) :
    embeddingDim R ≤ embeddingDim A := by
  classical
  let y : maximalIdeal R → maximalIdeal A := fun x =>
    ⟨algebraMap R A x.val, hm ▸ Ideal.mem_map_of_mem (algebraMap R A) x.property⟩
  have hmap {ι : Type} (x : ι → maximalIdeal R) :
      (Ideal.span (Set.range fun i => (x i).val)).map (algebraMap R A) =
        Ideal.span (Set.range fun i => (y (x i)).val) := by
    rw [Ideal.map_span, ← Set.range_comp] <;> rfl
  have hy : Submodule.span (ResidueField A) (Set.range fun i => jet A (y i)) = ⊤ := by
    apply (jet_span_iff y).mpr
    have he := hmap (fun x : maximalIdeal R => x)
    change (Ideal.span (Set.range (Subtype.val : maximalIdeal R → R))).map
        (algebraMap R A) = _ at he
    rw [Subtype.range_coe, Ideal.span_eq, hm] at he
    exact he.symm
  obtain ⟨b,hb,hs,hl⟩ := exists_linearIndependent (ResidueField A)
    (Set.range fun i => jet A (y i))
  choose x hx using fun i : b => hb i.property
  have hspan : Submodule.span (ResidueField A) (Set.range fun i => jet A (y (x i))) = ⊤ := by
    rw [show (fun i => jet A (y (x i))) = (Subtype.val : b → CotangentSpace A)
      from funext hx, Subtype.range_coe, hs, hy]
  have hxR : Ideal.span (Set.range fun i => (x i).val) = maximalIdeal R := by
    apply Ideal.map_injective_of_faithfullyFlat (B := A)
    rw [hmap, hm]
    exact (jet_span_iff (fun i => y (x i))).mp hspan
  have : Finite b := hl.finite
  letI := Fintype.ofFinite b
  exact (finrank_le_of_span_eq_top ((jet_span_iff x).mpr hxR)).trans
    hl.fintype_card_le_finrank

private theorem regular_descent (R A : Type) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] [Module.Flat R A]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A]
    [IsRegularLocalRing A] : IsRegularLocalRing R := by
  have : Module.FaithfullyFlat R A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hf : IsField (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
    Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
  letI := hf.toField
  have hh := height_map_eq_add (R := R) (S := A)
  rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.height_eq_zero_iff_eq_bot.mpr rfl,
    add_zero] at hh
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  rw [← hh, (regular_iff A).mp inferInstance]
  exact Nat.cast_le.mpr (embedding_dim_descent R A hm)

theorem etale_smooth_preimage {X : Scheme.{0}} (f : X ⟶ W) [Etale f]
    (p : W ⟶ Sp ℂ) [LocallyOfFiniteType p] :
    f ⁻¹ᵁ p.smoothLocus = (f ≫ p).smoothLocus := by
  ext x
  change f x ∈ p.smoothLocus ↔ x ∈ (f ≫ p).smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
  constructor
  · intro hx
    have hp : p.SmoothAt (f x) := ⟨p.fpAt _, hx⟩
    exact ((f.smoothAt x).comp hp).formal
  · intro hx
    have hp : (f ≫ p).SmoothAt x := ⟨(f ≫ p).fpAt _, hx⟩
    have := hp.isRegularLocalRing
    have := LocallyOfFiniteType.isLocallyNoetherian p
    have : IsNoetherianRing (W.Os (f x)) :=
      inferInstanceAs (IsNoetherianRing (W.presheaf.stalk (f x)))
    letI := (f.mapOs x).toAlgebra
    have : Module.Flat (W.Os (f x)) (X.Os x) := Flat.stalkMap f x
    have : IsLocalHom (algebraMap (W.Os (f x)) (X.Os x)) :=
      inferInstanceAs (IsLocalHom (f.mapOs x))
    have : Algebra.EssFiniteType (W.Os (f x)) (X.Os x) := (f.fpAt x).essFiniteType
    have : Algebra.FormallyUnramified (W.Os (f x)) (X.Os x) :=
      FormallyUnramified.stalkMap f x
    have hreg := regular_descent (W.Os (f x)) (X.Os x)
    have hs : p.SmoothAt (f x) := Scheme.Hom.smoothAt_iff_regular.mpr hreg
    exact hs.formal

theorem invariant_smooth {p : W ⟶ Sp ℂ} [LocallyOfFiniteType p]
    (h : pullback D.t a ⟶ W) [Etale h]
    (hπ : h ≫ p = pullback.snd D.t a ≫ p) :
    h ⁻¹ᵁ p.smoothLocus = pullback.snd D.t a ⁻¹ᵁ p.smoothLocus := by
  rw [etale_smooth_preimage h p, etale_smooth_preimage (pullback.snd D.t a) p]
  simp only [hπ]

theorem action_smooth {p : W ⟶ Sp ℂ} [LocallyOfFiniteType p]
    (h : pullback D.t a ⟶ W) [Etale h]
    (hπ : h ≫ p = pullback.snd D.t a ≫ p)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    HasAction D (p.smoothLocus.ι ≫ a) (p.smoothLocus.ι ≫ p) :=
  action_on_invariant_open (D := D) h hπ ha _ (invariant_smooth (D := D) h hπ)

end Positive
