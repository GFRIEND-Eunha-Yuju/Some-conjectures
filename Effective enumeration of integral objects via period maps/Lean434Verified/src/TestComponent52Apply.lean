import TestComponent52Sheet

/-! # Isolated nodes: reduce to one smooth model at the original complex place

The model and its comparison are constructed before any finite étale cover is
selected. No change of the given complex atlas, even by an automorphism of ℂ,
is required. In particular the period data can still be used on the same X. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage
variable {S Z X Y : Scheme.{0}} {D : Atlas S} {K F : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} {σ : K →+* ℂ}
  {u : X ⟶ Z} {π : X ⟶ Sp ℂ} {α : X ⟶ D.U}

/-- Only the sheet, its action and the dominant map are part of the remaining
geometric input. There is no action or descent datum on the entire resolution. -/
def HasTargetSheet (C : AtlasAction D α π) (p : Y ⟶ X) : Prop :=
  ∃ (V W : Scheme.{0}) (f : V ⟶ Y) (_ : IsFinite f) (_ : Etale f)
    (d : W ⟶ V) (_ : IsOpenImmersion d) (c : W ⟶ D.U) (ρ : W ⟶ Sp ℂ)
    (E : AtlasAction D c ρ) (_ : E.Equivariant C (d ≫ f ≫ p)) (_ : d ≫ f ≫ p ≫ π = ρ)
    (H : W.Opens) (_ : E.Saturated H) (T : SchFT ℂ) (g : H.toScheme ⟶ T.X)
    (_ : IsDominant g) (_ : E.Invariant H g) (_ : g ≫ T.π = H.ι ≫ ρ), OpenTarget T

theorem extend_place [NumberField F] (h : K ≤ F) (σ : K →+* ℂ) :
    ∃ τ : F →+* ℂ, Sp.map τ ≫ Sp.map (IntermediateField.inclusion h).toRingHom = Sp.map σ := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let := σ.toAlgebra
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let τ := IsAlgClosed.lift (R := K) (S := F) (M := ℂ)
  refine ⟨τ.toRingHom,?_⟩
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun x ↦ τ.commutes x)

variable {A : AtlasAction D a z} {C : AtlasAction D α π}

theorem lift_place [NumberField F] {h : K ≤ F} {v : Y ⟶ Z} {y : Y ⟶ Sp F}
    (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom))
    (sz : IsPullback u π z (Sp.map σ)) (hu : (C.compBase (Sp.map σ)).Equivariant A u) :
    ∃ (τ : F →+* ℂ) (w : X ⟶ Y), w ≫ v = u ∧ IsPullback w π y (Sp.map τ) ∧
      (C.compBase (Sp.map τ)).Equivariant (A.baseChange s) w := by
  obtain ⟨τ,he⟩ := extend_place h σ
  obtain ⟨w,hv,hw⟩ := s.exists_lift u (π ≫ Sp.map τ) (by rw [Category.assoc,he,sz.w])
  refine ⟨τ,w,hv,IsPullback.of_right ?_ hw s,?_⟩
  · rw [hv,he]; exact sz
  · intro P r x t hxt
    apply (A.carries_baseChange_iff s).mpr
    constructor
    · simpa only [Category.assoc,hv] using hu hxt
    · rw [Category.assoc,Category.assoc,hw,← Category.assoc,← Category.assoc,(C.ends hxt).2.2]

variable [GroupoidLaws D] [LocallyOfFiniteType z] [IsAffineHom z] [AlgebraicGeometry.IsReduced Z]
  [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  [IsSFT π] {b : Sp K ⟶ S}

/-- One smooth projective modification of the *given* complex node suffices.
It is surjective and unchanged over the full smooth locus. The extension,
resolution, normalization, equivariant refinement and comparison map have all
been eliminated from the input. -/
theorem reduce_to_smooth_sheet (e : z ≫ b = a ≫ D.p)
    (hf : (closedPoints Z \ (z.smoothLocus : Set Z)).Finite)
    (sz : IsPullback u π z (Sp.map σ)) (hu : (C.compBase (Sp.map σ)).Equivariant A u) :
    ∃ (M : Scheme.{0}) (p : M ⟶ X), IsProjective p ∧ Surjective p ∧
      IsIso (p ∣_ π.smoothLocus) ∧ Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧
      (HasTargetSheet C p → HasAtlasCertificate D a z) := by
  obtain ⟨F,hF,h,hres⟩ := arithmetic_resolution A e hf
  let i := Sp.map (IntermediateField.inclusion h).toRingHom
  let v := pullback.fst z i
  let y := pullback.snd z i
  have s : IsPullback v y z i := IsPullback.of_hasPullback z i
  have := isReduced_field_baseChange s
  obtain ⟨P,p,L,m,hp,sur,hn,hm⟩ := hres v y s
  obtain ⟨τ,w,_,sw,hw⟩ := lift_place s sz hu
  have sr := IsPullback.of_hasPullback p w
  obtain ⟨isoP,denseP,smP,qcP,projP⟩ := resolution_fibre sw hp sr
  have surP := MorphismProperty.of_isPullback (P := @Surjective) sr sur
  refine ⟨_,pullback.snd p w,projP,surP,isoP,denseP,smP,qcP,?_⟩
  rintro ⟨V,W,f,hf,het,d,hd,c,ρ,E,hc,ec,H,hH,T,g,dom,hi,eg,target⟩
  have ey : y ≫ i ≫ b = (v ≫ a) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  exact certificate_trans s (certificate_of_fibre_sheet L hn ey sw hw hp hm f d E hc ec hH g hi eg target)

#print axioms extend_place
#print axioms lift_place
#print axioms reduce_to_smooth_sheet
end Positive.Whole.AtlasAction.ArithmeticStage
end
