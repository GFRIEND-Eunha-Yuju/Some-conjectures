import TestSeven54Chow

/-! # Compatibility with reduction and the original analytic composite
The map to the atlas is the specified fibre isomorphism followed by no
reparametrization. The upper factor is obtained by a projective refinement. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Twelve.LegendreProduct.PolarizedOrbit (SiegelTarget)
open Positive.PathGeneration Positive.Whole.Seven44
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500

variable {X Y B : Scheme.{0}} {R : Bridge434.Cech.Atlas (Sp ℂ)} {J : ComplexAtlas R}

private theorem reduced_identification [AlgebraicGeometry.IsReduced X] (e : X ≅ J.obj.X) :
    ∃ d : X ⟶ J.reduced.obj.X, IsIso d ∧ d ≫ J.reductionObj.hom = e.hom := by
  obtain ⟨d,hd⟩ := AtlasReduction.exists_lift (Y := R.U) e.hom
  let k := J.reductionObj.hom
  change d ≫ k = e.hom at hd
  have h₁ : d ≫ k ≫ e.inv = 𝟙 X := by rw [← Category.assoc, hd, Iso.hom_inv_id]
  have h₂ : (k ≫ e.inv) ≫ d = 𝟙 J.reduced.obj.X := by
    apply (cancel_mono k).mp
    rw [Category.assoc, hd, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨d, ⟨k ≫ e.inv, h₁, h₂⟩, hd⟩

private theorem qp_of_iso [IsAffine X] (d : X ⟶ B) [IsIso d]
    (f : B ⟶ Sp ℂ) [LocallyOfFiniteType f] : IsQuasiProjective f := by
  have : IsQuasiProjective (d ≫ f) := IsQuasiProjective.of_affine _
  have := IsProjective.of_isClosedImmersion (inv d)
  have := IsProjective.isQuasiProjective (inv d)
  have h : IsQuasiProjective (inv d ≫ d ≫ f) := by infer_instance
  rwa [IsIso.inv_hom_id_assoc] at h

/-- The actual `objPoints` of the reduction participates in the commutative
square. In particular the factorization is pointwise, not just on a dense open. -/
theorem atlas_refinement [IsAffine X] [AlgebraicGeometry.IsReduced X]
    {f : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} [Smooth ρ]
    (e : X ≅ J.obj.X) (he : e.hom ≫ J.obj.π = f)
    (p : Y ⟶ X) [IsProper p] [Surjective p] [IrreducibleSpace Y] (hp : p ≫ f = ρ)
    (W : X.Opens) [IsIso (p ∣_ W)] (hd : Dense (p ⁻¹' (W : Set X))) :
    ∃ (U : Scheme.{0}) (i : U ⟶ J.reduced.obj.X), IsOpenImmersion i ∧ DenseRange i ∧
      ∃ (M : Resolution.Model (i ≫ J.reduced.obj.π)) (r : M.Y ⟶ J.reduced.obj.X)
        (hr : M.Resolves i J.reduced.obj.π r) (a : M.Y ⟶ Y) (ha : a ≫ ρ = M.π),
        J.objPoints ∘ r.an hr.over = (e.hom.an he ∘ p.an hp) ∘ a.an ha := by
  obtain ⟨d, hd', de⟩ := reduced_identification (J := J) e
  have df : d ≫ J.reduced.obj.π = f := by
    change d ≫ J.reductionObj.hom ≫ J.obj.π = f
    rw [← Category.assoc, de, he]
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsQuasiProjective J.reduced.obj.π := qp_of_iso d _
  have hs : Smooth (p ≫ d ≫ J.reduced.obj.π) := by rw [df, hp]; infer_instance
  obtain ⟨U,i,hi,hdi,M,a,hr⟩ := dominating_resolution p W hd d J.reduced.obj.π hs
  have ha : a ≫ ρ = M.π := by
    have h := hr.over
    rw [Category.assoc a, Category.assoc p, df, hp] at h
    exact h
  refine ⟨U,i,hi,hdi,M,_,hr,a,ha,?_⟩
  funext y
  apply Subtype.ext
  apply Scheme.pt.ext
  change (y.val.hom ≫ (a ≫ p ≫ d)) ≫ J.reductionObj.hom = ((y.val.hom ≫ a) ≫ p) ≫ e.hom
  simp only [Category.assoc, de]

private theorem pull_horizontal {n : ℕ} {A B : Type} [TopologicalSpace A] [Plots A]
    [TopologicalSpace B] [Plots B] {f : A → SiegelTarget n} {u : B → A} {y : B}
    (hh : Horizontal f (u y)) (hu : HolAt u y) : Horizontal (f ∘ u) y := by
  obtain ⟨Z,hZ,he,_⟩ := hh
  exact (horizontal_iff _ _).mpr ⟨Z ∘ u, fun j k ↦ (hZ j k).comp (f := u) hu,
    hu.continuousAt.eventually he⟩

/-- Consume the original Siegel map on the original atlas. Properness is
sufficient here because `atlas_refinement` constructs a projective resolution. -/
theorem seven_of_proper {n : ℕ} [IsAffine X] [AlgebraicGeometry.IsReduced X]
    {f : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} [Smooth ρ]
    (e : X ≅ J.obj.X) (he : e.hom ≫ J.obj.π = f)
    (p : Y ⟶ X) [IsProper p] [Surjective p] [IrreducibleSpace Y] (hp : p ≫ f = ρ)
    (W : X.Opens) [IsIso (p ∣_ W)] (hd : Dense (p ⁻¹' (W : Set X)))
    {F : J.obj.ratPt → SiegelTarget n} (hf : ∀ c, (F ⁻¹' {c}).Finite)
    (ha : ∀ u, F (J.source u) = F (J.target u))
    (hh : ∀ y, Horizontal (F ∘ (e.hom.an he ∘ p.an hp)) y) : SevenPeriod J := by
  obtain ⟨U,i,hi,hdi,M,r,hr,a,hρ,comm⟩ := atlas_refinement (J := J) e he p hp W hd
  refine seven_of_siegel (J := J) hr hdi hf ha ?_
  intro y
  rw [Function.comp_assoc, comm, ← Function.comp_assoc]
  exact pull_horizontal (hh _) (a.regAt_an hρ y)

end Q478.TheoremSeven.Seven54
end
