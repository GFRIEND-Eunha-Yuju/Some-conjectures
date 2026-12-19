import TestCone55Open
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.Active Positive.Active.RelativeDiagonal Seven53 Divisorial
open ComplexFibre (D)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable {W : Scheme.{0}}

abbrev atlasX := (R₀ coneAtlas complexPoint).U
abbrev atlasπ := (R₀ coneAtlas complexPoint).p
abbrev atlasBase := uMap coneAtlas complexPoint

theorem atlas_over : coneIso.inv ≫ πX = atlasπ ∧ coneIso.inv ≫ Resolution.ComplexCharts.base = atlasBase := by
  constructor
  · rw [← cone_over.1, Iso.inv_hom_id_assoc]
  · rw [← cone_over.2, Iso.inv_hom_id_assoc]

theorem atlas_prime (p : W ⟶ atlasX) [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 atlasX)) (hn : nnNormal W)
    (z : W) (hz : Order.coheight z = 1) :
    0 ≤ normalLogDiscrepancy (p ≫ coneIso.inv) (birational_comp _ _ hb) hn z hz ∧
    (normalLogDiscrepancy (p ≫ coneIso.inv) (birational_comp _ _ hb) hn z hz = 0 →
      p z = coneIso.hom (Index.f Exceptional.η)) := by
  obtain ⟨h,_,c⟩ := normal_log_canonical (p ≫ coneIso.inv) (birational_comp _ _ hb) hn z hz
  refine ⟨h, fun h0 ↦ ?_⟩
  rw [← c h0, ← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

abbrev atlasResolution : Index.Y ⟶ atlasX := Index.f ≫ coneIso.hom
instance atlas_proper : IsProper atlasResolution := by
  have : IsProper Index.f := Glue.proper_blowdown
  unfold atlasResolution; infer_instance

theorem atlas_birational : Scheme.BirationalOver atlasResolution (𝟙 atlasX) :=
  birational_comp Index.f coneIso.hom Glue.birational_blowdown

theorem sharp_eq (q : Index.Y ⟶ Sp D) [LocallyOfFiniteType q]
    (h : Scheme.BirationalOver q (𝟙 _)) (e : q = Index.f) :
    normalSquareOrder q h resolution_nnNormal Exceptional.η Exceptional.coheight_eta = -2 := by
  subst q
  exact theorem_7_1_joint_normal.sharp.2.1

theorem atlas_centre : Order.coheight (atlasResolution Exceptional.η) = 2 :=
  (coheight_eq_of_isOpenImmersion coneIso.hom).trans Exceptional.centre_codimension

theorem atlas_resolution_comp : atlasResolution ≫ coneIso.inv = Index.f := by
  rw [atlasResolution,Category.assoc,Iso.hom_inv_id,Category.comp_id]
