import TestKltGeometry44Cohom
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof

/-!
# Constant classes and formal neighbourhoods of a collided fibre

Use GAGA on *each thickening* (not just on the reduction). The map from
analytic constant classes to coherent cohomology factors through compatible
algebraic classes on the whole tower. This does not assume Hodge surjectivity.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent.Formal
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {E Y Z : Scheme.{0}} {f : E ⟶ Sp ℂ} {g : Y ⟶ Sp ℂ} {k : Z ⟶ Sp ℂ}

abbrev betti (g : Y ⟶ Sp ℂ) := AbSh.const (TopSite (g.An s₀)) ℂ

/-- The usual map from the analytic constant sheaf to the analytic structure sheaf. -/
def constants (g : Y ⟶ Sp ℂ) : (betti g).Hom (g.ASheaf s₀).self.ab where
  app y := (algebraMap ℂ (g.ASheaf s₀ y)).toAddMonoidHom
  map := Sheets.map_from_const fun c ↦ ((g.ASheaf s₀).holScalar c).isGlobal

private lemma gaga (g : Y ⟶ Sp ℂ) [IsProjective g] (q : ℤ) :
    Bijective ((g.anUnit s₀).toMod.H q) := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have bc := (QC.GAGA.canonical g s₀).module _ Y.𝒪.vb_self.fp (g.anUnit s₀).isBC_toMod q
  let := Y.𝒪.self.scalar g.spSections
  let := (g.ASheaf s₀).self.scalar (g.ASheaf s₀).holScalar
  exact bc.bijective (by rw [Sp.toRingHom_pt]; exact bijective_id)

private lemma natural (i : Y ⟶ Z) (hi : i ≫ k = g) (q : ℤ) :
    ((g.anUnit s₀).toMod.H q).comp (i.map𝒪.toMod.H q) =
      ((i.mapASheaf (s := s₀) hi).toMod.H q).comp ((k.anUnit s₀).toMod.H q) := by
  rw [← ModSh.Map.comp_H, ← ModSh.Map.comp_H]
  apply ModSh.Map.H_congr
  · rw [← TopSite.map_comp, ← TopSite.map_comp]
    exact congrArg TopSite.map (ContinuousMap.ext fun _ ↦ rfl)
  · exact fun v ↦ (i.mapASheaf_anRaw (s := s₀) hi v).symm

private def along (r : C(g.An s₀, f.An s₀)) : (betti f).Arrow (g.ASheaf s₀).self.ab :=
  (constants g).arrow.comp (AbSh.Arrow.const (TopSite.map r) (AddMonoidHom.id ℂ))

private lemma along_comp (i : Y ⟶ Z) (hi : i ≫ k = g)
    (r : C(g.An s₀, f.An s₀)) (s : C(k.An s₀, f.An s₀))
    (hr : ∀ y, s (i.an hi y) = r y) :
    (i.mapASheaf (s := s₀) hi).toMod.arrow.comp (along s) = along r := by
  apply AbSh.Arrow.ext
  · change ((TopSite.map s).comp (Geom.id _)).comp (TopSite.map _) =
      (TopSite.map r).comp (Geom.id _)
    rw [Geom.comp_id, Geom.comp_id, ← TopSite.map_comp]
    exact congrArg TopSite.map (ContinuousMap.ext hr)
  · intro y
    apply heq_of_eq
    exact AddMonoidHom.ext fun c ↦ (i.mapASheaf_isHol (s := s₀) hi y).commutes c

/-- Algebraize an analytic constant class pulled back from a common space. -/
private def lift [IsProjective g] (r : C(g.An s₀, f.An s₀)) (q : ℤ) :
    (betti f).H q →+ Y.𝒪.self.H q :=
  (AddEquiv.ofBijective _ (gaga g q)).symm.toAddMonoidHom.comp ((along r).H q)

private theorem lift_spec [IsProjective g] (r : C(g.An s₀, f.An s₀)) (q : ℤ) (a) :
    (g.anUnit s₀).toMod.H q (lift r q a) = (along r).H q a :=
  (AddEquiv.ofBijective _ (gaga g q)).apply_symm_apply _

private theorem lift_comp [IsProjective g] [IsProjective k] (i : Y ⟶ Z) (hi : i ≫ k = g)
    (r : C(g.An s₀, f.An s₀)) (s : C(k.An s₀, f.An s₀))
    (hr : ∀ y, s (i.an hi y) = r y) (q : ℤ) (a) :
    i.map𝒪.toMod.H q (lift s q a) = lift r q a := by
  apply (gaga g q).injective
  rw [← AddMonoidHom.comp_apply, natural i hi, AddMonoidHom.comp_apply, lift_spec, lift_spec,
    ← along_comp i hi r s hr, AbSh.Arrow.comp_H]
  rfl

private theorem lift_id [IsProjective f] (q : ℤ) (a : (betti f).H q) :
    (f.anUnit s₀).toMod.H q (lift (ContinuousMap.id (f.An s₀)) q a) = (constants f).H q a := by
  rw [lift_spec]
  have h : along (ContinuousMap.id (f.An s₀)) = (constants f).arrow := by
    apply AbSh.Arrow.ext
    · change (TopSite.map (ContinuousMap.id _)).comp (Geom.id _) = Geom.id _
      rw [Geom.comp_id, TopSite.map_id]
    · intro y; exact HEq.rfl
  rw [h, AbSh.Hom.arrow_H]

open Scheme.IdealSheafData
variable {B : Scheme.{0}} {ρ : B ⟶ Sp ℂ} {a : E ⟶ B}

/-- Nilpotent thickenings of the projective fibre in the quasi-projective
modification are themselves projective, even if the base is not proper. -/
private lemma thick_projective [IsQuasiProjective ρ] [IsProjective f]
    [AlgebraicGeometry.IsReduced E] (ha : a ≫ ρ = f) (J : B.IdealSheafData)
    (same : range a = (J.support : Set B)) :
    IsProjective (J.subschemeι ≫ ρ) ∧ ∃ u : E ⟶ J.subscheme, u ≫ J.subschemeι = a := by
  have eq : range a = range J.subschemeι := same.trans J.range_subschemeι.symm
  obtain ⟨u,hu⟩ := IsClosedImmersion.exists_lift_of_reduced a J.subschemeι eq.le
  have : AlgebraicGeometry.Surjective u := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := eq.ge (mem_range_self (f := J.subschemeι) y)
    refine ⟨x,J.subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hu,hx]
  let g := J.subschemeι ≫ ρ
  have := IsProjective.isProper f
  have : UniversallyClosed (u ≫ g) := by unfold g; rw [← Category.assoc,hu,ha]; infer_instance
  have := UniversallyClosed.of_comp_surjective u g
  have := IsQuasiProjective.of_isImmersion J.subschemeι
  have : IsQuasiProjective g := IsQuasiProjective.comp _ _
  have := IsQuasiProjective.isSeparated g
  have := IsQuasiProjective.locallyOfFiniteType g
  have : QuasiCompact g := IsQuasiProjective.quasiCompact
  exact ⟨(isProjective_iff g).mpr ⟨inferInstance,(isProper_iff g).mpr
    ⟨inferInstance,inferInstance,inferInstance⟩⟩,u,hu⟩

private lemma retract [IsClosedImmersion a] (ha : a ≫ ρ = f) (J : B.IdealSheafData)
    (same : range a = (J.support : Set B)) :
    ∃ r : C((J.subschemeι ≫ ρ).An s₀, f.An s₀),
      ∀ y, a.an ha (r y) = J.subschemeι.an (π' := ρ) rfl y := by
  have h (y : (J.subschemeι ≫ ρ).An s₀) : J.subschemeι.an (π' := ρ) rfl y ∈
      range (a.an (s := s₀) ha) := by
    rw [a.range_an_support ha,same,← J.range_subschemeι]
    exact ⟨y.val.support,rfl⟩
  choose r hr using h
  refine ⟨⟨r,(a.isEmbedding_an (s := s₀) ha).continuous_iff.mpr ?_⟩,hr⟩
  rw [show a.an ha ∘ r = J.subschemeι.an (π' := ρ) rfl from funext hr]
  exact J.subschemeι.continuous_an _

/-- A single compatible lift on *all* closed thickenings, including both
powers of the scheme-theoretic fibre ideal and powers of the reduced ideal.
The restriction to the reduction is the canonical Betti-to-analytic map. -/
theorem all_thickenings [IsQuasiProjective ρ] [IsProjective f] [IsClosedImmersion a]
    [AlgebraicGeometry.IsReduced E] (ha : a ≫ ρ = f) (q : ℤ) :
    ∃ L : ∀ J : B.IdealSheafData, range a = (J.support : Set B) →
        ((betti f).H q →+ J.subscheme.𝒪.self.H q),
      (∀ (J : B.IdealSheafData) h, ∃ u : E ⟶ J.subscheme, u ≫ J.subschemeι = a ∧
        ∀ c : (betti f).H q, (f.anUnit s₀).toMod.H q (u.map𝒪.toMod.H q (L J h c)) = (constants f).H q c) ∧
      ∀ (J K : B.IdealSheafData) hJ hK (le : J ≤ K) (c : (betti f).H q), (inclusion le).map𝒪.toMod.H q (L J hJ c) = L K hK c := by
  have proj := thick_projective ha
  choose r hr using retract ha
  let L (J : B.IdealSheafData) (h : range a = (J.support : Set B)) :=
    letI := (proj J h).1
    lift (r J h) q
  refine ⟨L,?_,?_⟩
  · intro J h
    obtain ⟨pj,u,hu⟩ := proj J h
    have hov : u ≫ J.subschemeι ≫ ρ = f := by rw [← Category.assoc,hu,ha]
    have comp (y : f.An s₀) : r J h (u.an hov y) = ContinuousMap.id _ y := by
      apply (a.isEmbedding_an (s := s₀) ha).injective
      rw [hr]
      apply Subtype.ext
      change J.subschemeι.pt (u.pt y.val) = a.pt y.val
      rw [← Scheme.pt.pt_comp,hu]
    refine ⟨u,hu,fun c ↦ ?_⟩
    unfold L
    rw [lift_comp u hov _ _ comp, lift_id]
  · intro J K hJ hK le c
    have := (proj J hJ).1
    have := (proj K hK).1
    have hov : inclusion le ≫ J.subschemeι ≫ ρ = K.subschemeι ≫ ρ := by
      rw [← Category.assoc,inclusion_subschemeι]
    apply lift_comp (inclusion le) hov (r K hK) (r J hJ) _ q c
    intro y
    apply (a.isEmbedding_an (s := s₀) ha).injective
    rw [hr,hr]
    apply Subtype.ext
    change J.subschemeι.pt ((inclusion le).pt y.val) = K.subschemeι.pt y.val
    rw [← Scheme.pt.pt_comp,inclusion_subschemeι]

#print axioms all_thickenings
end Positive.TheoremSix.KltDescent.Formal
