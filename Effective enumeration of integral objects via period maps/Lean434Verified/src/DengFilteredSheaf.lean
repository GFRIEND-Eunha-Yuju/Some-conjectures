import DengFilteredCompare

/-! # The analytic module sheaf of zero-weight filtered readings

Keep the punctured domain `OffOn D U` fixed as the centre varies.  The stalks
are exactly the submodules from `DengFilteredReadings`; regularity requires one
function representing the section at all sufficiently nearby centres.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {v w : OffOn D U → E}

private theorem eventually_punctOn_near {P : OffOn D U → Prop}
    (h : ∀ᶠ p in punctOn D y U, P p) :
    ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, P p := by
  simp only [punctOn, punct, comap_comap, away, eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

/-- Both the lift test and the growth estimates persist when moving the centre. -/
theorem Weight.eventually (hv : C.Weight v y) : ∀ᶠ z in 𝓝 y, C.Weight v z :=
  (eventually_punctOn_near hv.1).and (eventually_eventually_nhds.mpr hv.2)

omit [AddCommGroup E] [Module ℂ E] in
/-- Equality of two punctured germs persists at nearby centres. -/
theorem germ_eq_near (h : (↑v : Germ (punctOn D y U) E) = ↑w) :
    ∀ᶠ z in 𝓝 y, (↑v : Germ (punctOn D z U) E) = ↑w :=
  (eventually_punctOn_near (Germ.coe_eq.mp h)).mono fun _ hz ↦ Germ.coe_eq.mpr hz

variable (C)

/-- Use the germ of `v` wherever it has weight zero. The filler outside that
open locus is only to obtain a total family, not a claim of regularity there. -/
def sectionOf (v : OffOn D U → E) (z : Y.ratPt) : C.stalk z := by
  classical
  exact if hz : C.Weight v z then ⟨↑v, mem_stalk_iff.mpr hz⟩ else 0

theorem sectionOf_val (hv : C.Weight v y) :
    (C.sectionOf v y).val = (↑v : Germ (punctOn D y U) E) := by
  simp only [sectionOf, dite_eq_left hv]

/-- Local representatives give the sheaf axioms and the action of holomorphic germs. -/
def germData : ModSh.GermData (HolSheaf Y.ratPt) (fun z ↦ ↥(C.stalk z)) where
  RegAt y s := ∃ v : OffOn D U → E, ∀ᶠ z in 𝓝 y,
    (↑v : Germ (punctOn D z U) E) = (s z).val
  congr := by
    rintro x s t ⟨v,hv⟩ h
    exact ⟨v, (hv.and h).mono fun _ hz ↦ hz.1.trans (congrArg Subtype.val hz.2)⟩
  eventually := by
    rintro x s ⟨v,hv⟩
    exact (eventually_eventually_nhds.mpr hv).mono fun _ h ↦ ⟨v,h⟩
  exists_regAt := by
    intro x u
    obtain ⟨v,hv,hx⟩ := u.property
    exact ⟨C.sectionOf v, ⟨v, hv.eventually.mono fun _ h ↦ (C.sectionOf_val h).symm⟩,
      Subtype.ext ((C.sectionOf_val hv).trans hx)⟩
  local_eq := by
    rintro x s t ⟨v,hv⟩ ⟨w,hw⟩ he
    have h := germ_eq_near (hv.self_of_nhds.trans
      ((congrArg Subtype.val he).trans hw.self_of_nhds.symm))
    filter_upwards [hv,hw,h] with z hz hz' he' using Subtype.ext (hz.symm.trans (he'.trans hz'))
  zero := fun {_} ↦ ⟨0, Eventually.of_forall fun _ ↦ Germ.coe_zero⟩
  add := by
    rintro x s t ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨v + w, ?_⟩
    filter_upwards [hv,hw] with z hz hz'
    change (↑(v + w) : Germ (punctOn D z U) E) = (s z).val + (t z).val
    rw [← hz, ← hz']
    exact Germ.coe_add _ _
  neg := by
    rintro x s ⟨v,hv⟩
    refine ⟨-v, ?_⟩
    filter_upwards [hv] with z hz
    change (↑(-v) : Germ (punctOn D z U) E) = -(s z).val
    rw [← hz]
    exact Germ.coe_neg _
  smul := by
    rintro x a s ha ⟨v,hv⟩
    obtain ⟨f,hf,he⟩ := HolSheaf.regAt_iff.mp ha
    refine ⟨(fun p : OffOn D U ↦ f p.val.val) • v, ?_⟩
    filter_upwards [hf.eventually,he,hv] with z hz ha' hv'
    change (↑((fun p : OffOn D U ↦ f p.val.val) • v) : Germ (punctOn D z U) E) =
      (show HolOs z from a z) • (s z).val
    rw [← ha', ← hv']
    refine Eq.trans ?_ (Germ.coe_smul' (fun p : OffOn D U ↦ (holGerm z f).rep p.val.val) v)
    apply Germ.coe_eq.mpr
    have h := (holGerm_eq_iff (holGerm z f).holAt_rep hz).mp (HolOs.holGerm_rep _)
    filter_upwards [((punct_nhds D z).comp (punctOn_val D z U)).eventually h] with p hp
    exact congrArg (· • v p) hp.symm

/-- The zero-weight module sheaf, with stalk definitionally `C.stalk y`. -/
@[implicit_reducible]
def toMod : ModSh (HolSheaf Y.ratPt) := C.germData.modSh

/-- A single punctured function must represent the family at all nearby centres. -/
theorem regAt_iff {s : C.toMod.Raw} :
    C.toMod.RegAt y s ↔ ∃ v : OffOn D U → E, ∀ᶠ z in 𝓝 y,
      (↑v : Germ (punctOn D z U) E) = (s z).val :=
  C.germData.regAt_modSh

/-- Every filtered germ is the value of a locally regular family. -/
theorem exists_regAt (u : C.stalk y) :
    ∃ s : C.toMod.Raw, C.toMod.RegAt y s ∧ s y = u := by
  obtain ⟨s, hs, he⟩ := C.germData.exists_regAt u
  exact ⟨s, C.regAt_iff.mpr hs, he⟩

variable {C}

/-- The concrete extension by zero is regular at every centre of weight zero. -/
theorem Weight.regAt_sectionOf (hv : C.Weight v y) : C.toMod.RegAt y (C.sectionOf v) :=
  C.regAt_iff.mpr ⟨v, hv.eventually.mono fun _ h ↦ (C.sectionOf_val h).symm⟩

end Positive.Active.Deng.FilteredReadings
end
