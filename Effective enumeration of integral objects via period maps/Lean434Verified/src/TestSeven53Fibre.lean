import TestSeven53X

/-! # §7: complexifying the very same arithmetic presentations

The two comparisons commute with both projections. In particular these are
not arbitrary isomorphisms between spaces of the same dimension.
-/
noncomputable section
namespace Q478.TheoremSeven.Seven53
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct Positive Positive.Active Positive.Active.RelativeDiagonal
open Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Analytic
open ComplexFibre (D)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 5900

/-- The embedding factors through the same rational point as `both_presented`. -/
def complexPoint : Sp ℂ ⟶ Sp Ground := Sp.map (algebraMap ℚ ℂ) ≫ genericPoint

theorem complexPoint_eq : complexPoint = Spec.algebraMap Ground ℂ := by
  change Sp.map (algebraMap ℚ ℂ) ≫ Sp.map (algebraMap Ground ℚ) = Sp.map (algebraMap Ground ℂ)
  rw [← Sp.map_comp]
  apply congrArg Sp.map
  have := sixth_away
  apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ℤ))
  exact RingHom.ext fun z ↦ by simp

def surfaceAtlas := identityAtlas surfaceProjection
def coneAtlas := identityAtlas coneProjection

private theorem surfaceSquare : IsPullback (pX ℂ) (Sp.map (Fibre.changeX (algebraMap Ground ℂ)))
    complexPoint surfaceAtlas.p := by
  rw [complexPoint_eq]
  exact (theorem_7_1_joint_normal.surfaceFibres ℂ (algebraMap Ground ℂ)).1.flip

private theorem coneSquare : IsPullback πX Q478.Cone.QuotientModel.Resolution.ComplexCharts.base complexPoint coneAtlas.p := by
  rw [complexPoint_eq]
  exact theorem_7_1_joint_normal.coneFibre.1

def surfaceIso : XSpec ℂ ≅ (R₀ surfaceAtlas complexPoint).U := surfaceSquare.isoPullback
def coneIso : Sp D ≅ (R₀ coneAtlas complexPoint).U := coneSquare.isoPullback

theorem surface_over : surfaceIso.hom ≫ (R₀ surfaceAtlas complexPoint).p = pX ℂ ∧
    surfaceIso.hom ≫ uMap surfaceAtlas complexPoint = Sp.map (Fibre.changeX (algebraMap Ground ℂ)) :=
  ⟨surfaceSquare.isoPullback_hom_fst, surfaceSquare.isoPullback_hom_snd⟩

theorem cone_over : coneIso.hom ≫ (R₀ coneAtlas complexPoint).p = πX ∧
    coneIso.hom ≫ uMap coneAtlas complexPoint = Q478.Cone.QuotientModel.Resolution.ComplexCharts.base :=
  ⟨coneSquare.isoPullback_hom_fst, coneSquare.isoPullback_hom_snd⟩

private theorem iso_dim {X Y : Scheme.{0}} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph

/-- Dimensions on the object schemes of the base changed arithmetic atlases. -/
theorem atlas_dimensions :
    topologicalKrullDim (R₀ surfaceAtlas complexPoint).U = 2 ∧
    topologicalKrullDim (R₀ coneAtlas complexPoint).U = 3 ∧
    nnNormal (R₀ coneAtlas complexPoint).U := by
  refine ⟨(iso_dim surfaceIso).symm.trans ?_, (iso_dim coneIso).symm.trans ?_,
    nnNormal_of_open coneIso.inv theorem_7_1_joint_normal.normal⟩
  · exact (surface_witness.2.1 ℂ).2.2.2.2
  · exact threefold_witness.2.2.1

section Fibre
variable {X : Scheme.{0}} (p : X ⟶ Sp Ground) [IsSeparated p]

private theorem fibreSft (h : PresentedInfinite p genericPoint) :
    IsSFT (pullback.fst complexPoint (identityAtlas p).p) := by
  have : IsAffine X := h.2.1
  have : LocallyOfFiniteType p := h.2.2.1
  have : IsSFT p := { }
  change IsSFT (pullback.fst complexPoint p)
  infer_instance

/-- Source and target really coincide, even after base change. -/
theorem identity_arrows : (R₀ (identityAtlas p) complexPoint).s =
    (R₀ (identityAtlas p) complexPoint).t := rfl
end Fibre

def surfaceJ : ComplexAtlas (R₀ surfaceAtlas complexPoint) := by
  letI : IsSFT (pullback.fst complexPoint surfaceAtlas.p) := fibreSft _ both_presented.1
  exact J₀ surfaceAtlas complexPoint

def coneJ : ComplexAtlas (R₀ coneAtlas complexPoint) := by
  letI : IsSFT (pullback.fst complexPoint coneAtlas.p) := fibreSft _ both_presented.2
  exact J₀ coneAtlas complexPoint

/-- Transfer the original map by the inverse scheme isomorphism, not a new
choice of a finite-fibre function. -/
private theorem over_inv {X Y B : Scheme.{0}} {u : X ⟶ B} {v : Y ⟶ B}
    (e : X ≅ Y) (h : e.hom ≫ v = u) : e.inv ≫ u = v := by
  rw [← h, Iso.inv_hom_id_assoc]

def surfacePoint : surfaceJ.obj.ratPt → Fibre.XAn :=
  surfaceIso.inv.an (over_inv surfaceIso surface_over.1)

def conePoint : coneJ.obj.ratPt → ComplexFibre.XAn :=
  coneIso.inv.an (over_inv coneIso cone_over.1)

theorem surface_injective : Function.Injective surfacePoint :=
  fun _ _ h ↦ Subtype.ext (surfaceIso.inv.pt_injective (congrArg Subtype.val h))

theorem cone_injective : Function.Injective conePoint :=
  fun _ _ h ↦ Subtype.ext (coneIso.inv.pt_injective (congrArg Subtype.val h))

def surfaceMap := Joint.siegel ∘ surfacePoint
def coneMap := PeriodJoint.siegel ∘ conePoint

/-- Finite fibres are imposed on the original atlas, not its resolution. -/
theorem finite_and_invariant :
    ((∀ c, (surfaceMap ⁻¹' {c}).Finite) ∧
      (∀ a, surfaceMap (surfaceJ.source a) = surfaceMap (surfaceJ.target a))) ∧
    ((∀ c, (coneMap ⁻¹' {c}).Finite) ∧
      (∀ a, coneMap (coneJ.source a) = coneMap (coneJ.target a))) := by
  refine ⟨⟨fun c ↦ ?_, fun _ ↦ rfl⟩, fun c ↦ ?_, fun _ ↦ rfl⟩
  · change (surfacePoint ⁻¹' {x | Joint.siegel x = c}).Finite
    exact (two_failures_of_lifting.1.2.1 c).preimage surface_injective.injOn
  · change (conePoint ⁻¹' {x | PeriodJoint.siegel x = c}).Finite
    exact (two_failures_of_lifting.2.2.1 c).preimage cone_injective.injOn

def surfaceToAtlas : Fibre.XAn → surfaceJ.obj.ratPt := surfaceIso.hom.an surface_over.1
def coneToAtlas : ComplexFibre.XAn → coneJ.obj.ratPt := coneIso.hom.an cone_over.1

theorem surface_roundtrip (x : Fibre.XAn) : surfacePoint (surfaceToAtlas x) = x := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (x.val.hom ≫ surfaceIso.hom) ≫ surfaceIso.inv = x.val.hom
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem cone_roundtrip (x : ComplexFibre.XAn) : conePoint (coneToAtlas x) = x := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (x.val.hom ≫ coneIso.hom) ≫ coneIso.inv = x.val.hom
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem point_bijections : Function.Bijective surfacePoint ∧ Function.Bijective conePoint :=
  ⟨⟨surface_injective, fun x ↦ ⟨_, surface_roundtrip x⟩⟩,
    cone_injective, fun x ↦ ⟨_, cone_roundtrip x⟩⟩

def surfaceDown := surfaceToAtlas ∘ Fibre.normalize
def coneDown := coneToAtlas ∘ PeriodJoint.down

theorem resolution_composites :
    surfaceMap ∘ surfaceDown = Joint.siegel ∘ Fibre.normalize ∧
    coneMap ∘ coneDown = PeriodJoint.siegel ∘ PeriodJoint.down :=
  ⟨funext fun y ↦ congrArg Joint.siegel (surface_roundtrip (Fibre.normalize y)),
    funext fun z ↦ congrArg PeriodJoint.siegel (cone_roundtrip (PeriodJoint.down z))⟩

/-- `Horizontal` is the concrete Siegel/plot test of TheoremSeven, not the
abstract pure-domain `AfterResolution` predicate. Only the surface composite
has finite fibres; the exceptional curves of the other example are not lost. -/
theorem atlas_resolved_siegel :
    (∀ y, Horizontal (surfaceMap ∘ surfaceDown) y) ∧
    (∀ z, Horizontal (coneMap ∘ coneDown) z) ∧
    (∀ c, ((surfaceMap ∘ surfaceDown) ⁻¹' {c}).Finite) ∧
    ¬ ((coneMap ∘ coneDown) ⁻¹' {PeriodJoint.siegel ComplexFibre.branchPoint}).Countable := by
  rw [resolution_composites.1, resolution_composites.2]
  exact ⟨two_failures_of_lifting.1.2.2.1, two_failures_of_lifting.2.2.2.1,
    two_failures_of_lifting.1.2.2.2.1, threefold_witness.2.2.2.2.2.2.2.2⟩

end Q478.TheoremSeven.Seven53
end
