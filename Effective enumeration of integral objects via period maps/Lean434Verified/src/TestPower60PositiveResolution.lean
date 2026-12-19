import TestPower60PositiveChart
import OAI.NumberTheory.Transcendence.Geo.Resolution.Output
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Keep the ample-unit witness in embedded resolution. The ambient scheme is
smooth, not the scheme to be resolved. The prescribed open cuts out exactly
the inverse image of one chart there. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Resolution
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {K : Type} [Field K] [CharZero K] {U X B : Scheme.{0}}

private lemma chart_smooth (S : Scheme.{0}) (σ : Type) [Finite σ] :
    Smooth (prod.fst : S ⨯ PSpace σ ⟶ S) := by
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Hom.smoothAt _ _

private lemma ample_chart_immersion {σ : Type} [Finite σ] {S : Scheme.{0}} [IsAffine S]
    (a : B ⟶ S ⨯ PSpace σ) [IsImmersion a] [CompactSpace B] (k : σ) :
    AmpleUnit (Set.range (a ⁻¹ᵁ PSpace.relChart S k).ι) := by
  rw [Scheme.Opens.range_ι]
  have : IsAffineHom (prod.snd : S ⨯ PSpace σ ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  refine ⟨_, _, ((PSpace.isAmple_O1 σ).pull_affine prod.snd).pull_immersion a,
    (PSpace.reg_relX S k).pull a, fun x => ?_⟩
  exact (isUnit_map_iff (a.mapOs x) _).trans (PSpace.isUnit_relX S k (a x))

private lemma closed_in_chart (i : X ⟶ B) [IsClosedImmersion i]
    (g : U ⟶ X) [IsOpenImmersion g] (V : B.Opens)
    (h : ∀ x, i x ∈ V ↔ x ∈ Set.range g) :
    ∃ l : U ⟶ V, IsClosedImmersion l ∧ l ≫ V.ι = g ≫ i := by
  have sub : Set.range (g ≫ i) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨u, rfl⟩
    exact (h _).mpr (Set.mem_range_self u)
  let l := IsOpenImmersion.lift V.ι (g ≫ i) sub
  have e : l ≫ V.ι = g ≫ i := IsOpenImmersion.lift_fac ..
  have sq : IsPullback l g V.ι i := by
    refine IsPullback.mk' e (fun _ _ _ _ hg => (cancel_mono g).mp hg) ?_
    intro Z a b hab
    have le : Set.range b ⊆ Set.range g := by
      rintro _ ⟨z,rfl⟩
      apply (h _).mp
      rw [← Hom.comp_apply, ← hab, Hom.comp_apply]
      exact (a z).property
    refine ⟨IsOpenImmersion.lift g b le, ?_, IsOpenImmersion.lift_fac ..⟩
    rw [← cancel_mono V.ι, Category.assoc, e, ← Category.assoc,
      IsOpenImmersion.lift_fac, hab]
  exact ⟨l, MorphismProperty.of_isPullback sq.flip inferInstance, e⟩

-- Factor the output through the original closed subscheme as in Resolution/Main.
private lemma ambient_positive {f : X ⟶ Sp K} {g : U ⟶ X} [IsOpenImmersion g]
    (hs : Smooth (g ≫ f)) (b : B ⟶ Sp K) [Smooth b] [IsQuasiProjective b]
    (i : X ⟶ B) [IsClosedImmersion i] (e : i ≫ b = f)
    (V : B.Opens) (hv : AmpleUnit (Set.range V.ι))
    (h : ∀ x, i x ∈ V ↔ x ∈ Set.range g) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ AmpleUnit (Set.range M.j) := by
  obtain ⟨l, _, el⟩ := closed_in_chart i g V h
  have snc : (g ≫ f).SNC Empty.elim := Hom.snc_empty.mpr hs
  obtain ⟨M,q,r,_,ha⟩ := embedded b V.ι l (by rw [el, Category.assoc, e]) snc
  rw [el] at r
  have := Smooth.isReduced M.π
  have : IsDominant M.j := ⟨M.dense⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant M.j
  have le : i.ker ≤ q.ker := by
    have eq : (g ≫ i).ker = q.ker := by
      rw [← r.comm, Hom.ker_comp, M.j.ker_eq_bot, IdealSheafData.map_bot]
    rw [← eq, Hom.ker_comp, ← IdealSheafData.map_bot]
    exact map_mono i bot_le
  let p := IsClosedImmersion.lift i q le
  have fac : p ≫ i = q := IsClosedImmersion.lift_fac ..
  have := IsProjective.of_isClosedImmersion i
  have : IsProjective p := by rw [← IsProjective.comp_iff p i, fac]; exact r.projective
  refine ⟨M,p,M.resolves_of ?_ ?_ ?_,ha hv⟩
  · exact (congrArg (p ≫ ·) e.symm).trans (by rw [← Category.assoc, fac, r.over])
  · rw [← cancel_mono i, Category.assoc, fac, r.comm]
  · rw [← r.preimage, ← fac]
    rintro y ⟨x,hx⟩
    exact ⟨x,congrArg i hx⟩

/-- Resolution of a possibly singular quasi-projective scheme preserving the
specified ample unit open, with the exact preimage in `Resolves.preimage`. -/
theorem resolve_positive (g : U ⟶ X) [IsOpenImmersion g] (f : X ⟶ Sp K)
    [IsQuasiProjective f] (hs : Smooth (g ≫ f)) (ha : AmpleUnit (Set.range g)) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ AmpleUnit (Set.range M.j) := by
  have := IsQuasiProjective.locallyOfFiniteType f
  obtain ⟨σ, _, v, k, hl, h⟩ := ampleUnit_chart f ha
  obtain ⟨B,i,a,_,_,eq⟩ := IsImmersion.isImmersion_iff_exists.mp hl
  have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Sp K ⨯ PSpace σ ⟶ Sp K)
  have := IsQuasiProjective.of_isImmersion a
  have : QuasiCompact a := IsQuasiProjective.quasiCompact
  have : QuasiCompact (prod.fst : Sp K ⨯ PSpace σ ⟶ Sp K) := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace (a ≫ prod.fst)
  have := chart_smooth (Sp K) σ
  refine ambient_positive hs (a ≫ prod.fst) i (by rw [← Category.assoc, eq, prod.lift_fst])
    _ (ample_chart_immersion a k) (fun x => ?_)
  change ((i ≫ a) ≫ prod.snd) x ∈ PSpace.chart k ↔ _
  rw [eq, prod.lift_snd]
  exact h x

#print axioms resolve_positive
end Q478.Power60
