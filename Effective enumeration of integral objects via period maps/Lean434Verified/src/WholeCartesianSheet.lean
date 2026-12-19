import WholeCompleteAction
import WholeNormalCertificate

/-! # Passing from a cartesian comparison to the chosen sheet of Proposition 4.2

The finite étale scheme over the window can be disconnected. Only a clopen
part of it needs a common dense open with the projective model. The map
on the normalization need not cover its other components. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole.NormalModification
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc
variable {F : IntermediateField ℚ ℂ} {S Z : Scheme.{0}} {D : Atlas S}
  {a : Z ⟶ D.U} {π : Z ⟶ Sp F} {A : AtlasAction D a π} (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization

/-- The input at the Riemann existence / spreading boundary: transport on
one saturated patch is base change of transport on its base with the
coordinate in the cover of the window fixed. No surjectivity on the
normalization or on the chosen sheet is required here. -/
def CartesianWindow : Prop :=
  ∃ (V : Scheme.{0}) (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (C : AtlasAction D (q ≫ p ≫ a) (q ≫ p ≫ π)) (_ : C.Equivariant M.action q)
    (R : (N).Opens) (hR : M.action.Saturated R) (B : Scheme.{0}) (_ : PreconnectedSpace B)
    (_ : 0 < topologicalKrullDim B) (β : B ⟶ Sp F) (_ : LocallyOfFiniteType β)
    (_ : QuasiCompact β) (g : R.toScheme ⟶ B) (_ : Surjective g)
    (hg : M.action.Invariant R g) (_ : g ≫ β = R.ι ≫ p ≫ π)
    (T : Scheme.{0}) (r : T ⟶ B) (_ : IsFinite r) (_ : Etale r)
    (f : (q ⁻¹ᵁ R).toScheme ⟶ T) (sq : IsPullback (q ∣_ R) f g r)
    (_ : actionPullbackMap D.t (q ≫ p ≫ a) (q ⁻¹ᵁ R).ι rfl ≫ C.act =
      M.action.pullTransport hR hg sq ≫ (q ⁻¹ᵁ R).ι)
    (W : T.Opens) (_ : IsClopen (W : Set T)) (U : W.toScheme.Opens) (_ : IsDominant U.ι)
    (Y : Scheme.{0}) (ρ : Y ⟶ Sp F) (_ : Smooth ρ) (_ : IsIntegral Y)
    (_ : GeometricallyIrreducible ρ) (_ : IsProjective ρ)
    (j : U.toScheme ⟶ Y) (_ : IsOpenImmersion j) (_ : IsDominant j),
    j ≫ ρ = U.ι ≫ W.ι ≫ r ≫ β ∧ Big (canonical ρ)

/-- The chosen part is onto because its image is clopen and nonempty.
Its nonemptiness follows from dominance into the integral model. -/
theorem clopen_sheet {T B Y : Scheme.{0}} [PreconnectedSpace B] [Nonempty Y]
    (r : T ⟶ B) [IsFinite r] [Etale r] (W : T.Opens) (hw : IsClopen (W : Set T))
    (U : W.toScheme.Opens) (j : U.toScheme ⟶ Y) [IsDominant j] :
    IsFinite (W.ι ≫ r) ∧ Etale (W.ι ≫ r) ∧ Surjective (W.ι ≫ r) := by
  have : IsClosedImmersion W.ι := .of_isPreimmersion _ (by rw [W.range_ι]; exact hw.isClosed)
  refine ⟨inferInstance,inferInstance,?_⟩
  have hc : IsClopen (Set.range (W.ι ≫ r)) :=
    ⟨(W.ι ≫ r).isClosedMap.isClosed_range,(W.ι ≫ r).isOpenMap.isOpen_range⟩
  obtain ⟨u⟩ := j.denseRange.nonempty
  rw [surjective_iff,← Set.range_eq_univ]
  exact hc.eq_univ ⟨_,U.ι u,rfl⟩

open AtlasAction in
theorem sheet_of_cartesian [GroupoidLaws D] (h : M.CartesianWindow) : M.Sheet := by
  obtain ⟨V,q,hq,he,C,hC,R,hR,B,hB,hd,β,hft,hqc,g,hs,hg,hβ,T,r,hr,her,f,sq,hc,
    W,hW,U,hU,Y,ρ,hsm,hY,hgi,hpr,j,hj,hjd,hb,hbig⟩ := h
  obtain ⟨hf,het,hsur⟩ := clopen_sheet r W hW U j
  obtain ⟨hL,hi,hdom⟩ := hC.pull_invariant hR hg sq hc
  have := hdom hs
  let L := q ⁻¹ᵁ R
  have hσ : f ≫ r ≫ β = L.ι ≫ q ≫ p ≫ π := by
    rw [← Category.assoc,← sq.w,Category.assoc,hβ,morphismRestrict_ι_assoc]
  have hsat := C.saturated_targetOpen L hL f hi W
  have hinv : C.Invariant (targetOpen L f W) (restrictTarget L f W) := C.invariant_restrictTarget L f hi W
  have := isDominant_restrictTarget L f W
  have ho : restrictTarget L f W ≫ W.ι ≫ r ≫ β = (targetOpen L f W).ι ≫ q ≫ p ≫ π := by
    rw [restrictTarget_ι_assoc,hσ,Scheme.homOfLE_ι_assoc]
  obtain ⟨V',q',hq',he',hs',E,hE,L',hL',f',hf',hi',ho'⟩ :=
    hC.complete_patch rfl hsat hinv ho
  have hft' : LocallyOfFiniteType (W.ι ≫ r ≫ β) := by rw [← Category.assoc]; infer_instance
  have hqc' : QuasiCompact (W.ι ≫ r ≫ β) := by rw [← Category.assoc]; infer_instance
  exact ⟨V',q',hq',he',hs',E,hE,L',hL',_,_,hft',hqc',f',hf',hi',ho',B,hd,_,hf,het,hsur,
    U,hU,Y,ρ,hsm,hY,hgi,hpr,j,hj,hjd,hb,hbig⟩

#print axioms clopen_sheet
#print axioms sheet_of_cartesian
end
end Positive.Whole.NormalModification
