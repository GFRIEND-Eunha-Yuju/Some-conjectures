import WholeActionGroupoid
import WholeNormalModification
import WholeCoverSaturation
import WholePositiveNode
import ComponentLaws
import MinimalPart
import PathAction
import PeriodFrames

/-! # The complex action atlas on the normalization of a saturated node

Keep the whole action groupoid, including its inertia. For connected RET
choose a positive-dimensional minimal saturated clopen, not an arbitrary
connected component. Smoothness is used only on the inverse image of the
open defining the normalization; the full object scheme is normal.
-/
open Set AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open Positive.Active Positive.PathGeneration
open OAI.NumberTheory.Transcendence

namespace Positive.Whole
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 650000

/-- A clopen of the complex points descends to a clopen of the object
scheme. Its invariance can be checked on complex points of the *arrows*,
since agreement of the two clopen inverse images is a closed condition. -/
theorem analytic_saturatedConnected {B : Scheme.{0}} {R : Atlas B} {J : ComplexAtlas R}
    (hc : Positive.Active.SaturatedConnected J) :
    Q478.Twelve.PeriodFrames.SaturatedConnected J.source J.target := by
  intro V hV hs hn
  have : IsSFT J.obj.π := J.objFT
  have : IsSFT J.arr.π := J.arrFT
  let s := Sp.pt (RingHom.id ℂ)
  obtain ⟨W, hW, hw⟩ := J.obj.π.clopen_of_an s (U := V) hV
  have mem (x : J.obj.ratPt) : x.val.support ∈ W ↔ x ∈ V :=
    Set.ext_iff.mp hw x
  have sat (r : R.R) : R.s r ∈ W ↔ R.t r ∈ W := by
    apply (J.arr.π.denseRange_anSupport s).induction_on
      (p := fun t => R.s t ∈ W ↔ R.t t ∈ W) r
    · have h₁ := hW.preimage R.s.continuous
      have h₂ := hW.preimage R.t.continuous
      have he : {t : R.R | R.s t ∈ W ↔ R.t t ∈ W} =
          (R.s ⁻¹' W ∩ R.t ⁻¹' W) ∪ ((R.s ⁻¹' W)ᶜ ∩ (R.t ⁻¹' W)ᶜ) := by
        ext t
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
        tauto
      rw [he]
      exact ((h₁.inter h₂).union (h₁.compl.inter h₂.compl)).isClosed
    · intro t
      change R.s t.val.support ∈ W ↔ R.t t.val.support ∈ W
      rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt]
      exact (mem (J.source t)).trans ((hs t).trans (mem (J.target t)).symm)
  obtain ⟨x, hx⟩ := hn
  have h := hc.2 W hW sat ⟨_, (mem x).mpr hx⟩
  exact eq_univ_of_forall fun y => (mem y).mp (h.symm ▸ mem_univ _)

variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
  {b : Sp ℂ ⟶ S} {A : AtlasAction D a π}

namespace NormalModification
attribute [local instance] NormalModification.qc
variable (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization

/-- The original smooth window pulls back to a dense saturated smooth open. -/
theorem smooth_window :
    M.action.Saturated (p ⁻¹ᵁ M.O) ∧ Dense (p ⁻¹' (M.O : Set Z)) ∧
      Smooth ((p ⁻¹ᵁ M.O).ι ≫ p ≫ π) := by
  have h : M.action.Equivariant A p := M.equivariant
  refine ⟨h.saturated_preimage M.stable, norm_dense M.O, ?_⟩
  have := M.iso
  have := M.smooth
  rw [← morphismRestrict_ι_assoc]
  infer_instance

theorem positive (hd : 0 < topologicalKrullDim Z) : 0 < topologicalKrullDim N := by
  have := M.finite
  have := M.onto
  exact positive_of_dominant_finite p hd

theorem over_base (e : π ≫ b = a ≫ D.p) : (p ≫ a) ≫ D.p = (p ≫ π) ≫ b := by
  rw [Category.assoc, Category.assoc, e]

variable [IsAffine Z]

theorem affine : IsAffine N := by
  have := M.finite
  exact isAffine_of_isAffineHom p

theorem isSFT [LocallyOfFiniteType π] : IsSFT (p ≫ π) := by
  have := M.finite
  constructor

variable [GroupoidLaws D] (e : π ≫ b = a ≫ D.p)

/-- Use the given lifted action itself. Separation is relative to `Sp ℂ`;
there is no separation hypothesis on `S`. -/
abbrev complexGroupoid : Atlas (Sp ℂ) := by
  have := M.finite
  exact M.action.groupoid b (M.over_base e)

theorem complexGroupoid_laws : GroupoidLaws (M.complexGroupoid e) := by
  have := M.finite
  exact M.action.groupoid_laws b (M.over_base e)

/-- Both endpoint comparisons use the same projection to the original arrows. -/
theorem cartesian :
    IsPullback (pullback.fst D.t (p ≫ a)) (M.complexGroupoid e).s D.s (p ≫ a) ∧
    IsPullback (pullback.fst D.t (p ≫ a)) (M.complexGroupoid e).t D.t (p ≫ a) :=
  ⟨M.action.source_cartesian, IsPullback.of_hasPullback D.t (p ≫ a)⟩

variable [LocallyOfFiniteType π]

/-- Separated finite type on objects comes from the finite normalization;
on arrows it follows from the finite diagonal of the action groupoid. -/
def complex : ComplexAtlas (M.complexGroupoid e) where
  base := (M.complexGroupoid e).p
  compat := (M.complexGroupoid e).over
  objFT := M.isSFT
  arrFT := by
    let R := M.complexGroupoid e
    have hp : IsSFT R.p := M.isSFT
    have hf : IsFinite (pullback.lift R.s R.t R.over) := R.finite
    change IsSFT (R.s ≫ R.p)
    rw [← pullback.lift_fst_assoc R.s R.t R.over]
    constructor

theorem complex_base : (M.complex e).base = p ≫ π := rfl

theorem part_base (C : Positive.Active.Part (M.complex e)) : C.complex.base = C.atlas.p :=
  C.e.over.symm

theorem exists_part (hd : 0 < topologicalKrullDim Z) :
    Nonempty (Positive.Active.Part (M.complex e)) :=
  Positive.Active.exists_part (M.complex e) (M.positive hd)

/-- The selected part retains both Cartesian squares over `D`. -/
theorem part_cartesian (C : Positive.Active.Part (M.complex e)) :
    IsPullback (C.map ≫ pullback.fst D.t (p ≫ a)) C.atlas.s D.s (C.e.hom ≫ p ≫ a) ∧
    IsPullback (C.map ≫ pullback.fst D.t (p ≫ a)) C.atlas.t D.t (C.e.hom ≫ p ≫ a) :=
  ⟨C.source (M.cartesian e).1, C.target (M.cartesian e).2⟩

/-- All geometric inputs for connected RET, on the very same part. -/
theorem part_geometry (C : Positive.Active.Part (M.complex e)) :
    GroupoidLaws C.atlas ∧ IsAffine C.atlas.U ∧ nnNormal C.atlas.U ∧
      0 < topologicalKrullDim C.atlas.U ∧
      Q478.Twelve.PeriodFrames.SaturatedConnected C.complex.source C.complex.target := by
  have := M.complexGroupoid_laws e
  have : IsAffine (M.complex e).obj.X := M.affine
  exact ⟨C.laws, isAffine_of_isAffineHom C.e.hom, nnNormal_of_open C.e.hom M.normal,
    C.pos, analytic_saturatedConnected C.saturatedConnected⟩

/-- The same smooth open works on the chosen part. Neither a new smooth
locus nor a generic avoidance hypothesis is needed. -/
theorem part_smooth_window (C : Positive.Active.Part (M.complex e)) :
    let U := C.e.hom ⁻¹ᵁ (p ⁻¹ᵁ M.O)
    C.atlas.s ⁻¹ᵁ U = C.atlas.t ⁻¹ᵁ U ∧ Dense (U : Set C.X.X) ∧
      Smooth (U.ι ≫ C.complex.base) := by
  let V := p ⁻¹ᵁ M.O
  obtain ⟨hs, hd, hsm⟩ := M.smooth_window
  have he : (M.complexGroupoid e).s ⁻¹ᵁ V = (M.complexGroupoid e).t ⁻¹ᵁ V := hs
  refine ⟨?_, hd.preimage C.e.hom.isOpenMap, ?_⟩
  · change C.atlas.s ⁻¹ᵁ (C.e.hom ⁻¹ᵁ V) = C.atlas.t ⁻¹ᵁ (C.e.hom ⁻¹ᵁ V)
    have h₁ : C.atlas.s ≫ C.e.hom = C.map ≫ (M.complexGroupoid e).s :=
      RestrictedAtlas.source _ _ _
    have h₂ : C.atlas.t ≫ C.e.hom = C.map ≫ (M.complexGroupoid e).t :=
      (RestrictedAtlas.target _ _ _).w.symm
    rw [← Scheme.Hom.comp_preimage C.atlas.s C.e.hom V,
      ← Scheme.Hom.comp_preimage C.atlas.t C.e.hom V, h₁, h₂,
      Scheme.Hom.comp_preimage C.map _ V, Scheme.Hom.comp_preimage C.map _ V, he]
  · have hb : C.e.hom ≫ (p ≫ π) = C.complex.base := C.e.over
    change Smooth ((C.e.hom ⁻¹ᵁ V).ι ≫ C.complex.base)
    rw [← hb, ← morphismRestrict_ι_assoc]
    infer_instance

section RET
open Q478.Cover Q478.Cover.BoundaryInertia Positive.TransportAdapter
variable (C : Positive.Active.Part (M.complex e))

/-- Direct call to RET on the positive saturated part. The remaining data
are the actual transport and the requested loops and finite avoidance set.
Normality, affineness and analytic saturated connectedness are derived. -/
theorem ret_boundary_action {E : Type} [TopologicalSpace E]
    {f : E → C.complex.obj.ratPt} {L : C.complex.arr.ratPt → E → E}
    {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace (W ≃ₗ[ℝ] W)] [DiscreteTopology (W ≃ₗ[ℝ] W)]
    {d : (W ≃ₗ[ℝ] W) → E → E} (Δ : Deck f d) (he : Equivariant f d C.complex.source L)
    (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (h : C.complex.Laws f L) (z : E)
    {I : Type} [Finite I] {k : I → ℕ} (x : I → C.complex.obj.ratPt)
    (γ : (i : I) → Fin (k i) → FundamentalGroup C.complex.obj.ratPt (x i))
    (m : ℕ) (T : Set (Δ.loopGroup he z)) (hT : T.Finite) :
    ∃ ρ : (i : I) → FundamentalGroup C.complex.obj.ratPt (x i) →* Δ.loopGroup he z,
      (∀ i, ∃ v : f ⁻¹' {x i}, Route f C.complex.source L z v.val ∧
        ∀ δ, d (ρ i δ).val⁻¹ v.val = (hf.monodromyPerm (x i) δ v).val) ∧
      ∃ q : FiniteImage (Δ.loopGroup he z), BoundaryReduction (fun i j => ρ i (γ i j)) m T q ∧
        Nonempty (C.complex.ActionModel f d L z q) := by
  obtain ⟨_, ha, hn, _, hc⟩ := M.part_geometry e C
  exact C.complex.ret_boundary_action Δ he hn hf hsurj h hc z x γ m T hT

end RET
end NormalModification

section Nodes
variable [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]

/-- Start with a closed reduced saturated node over `ℂ`, before choosing an
atlas action, its normalization, or a positive-dimensional part. -/
theorem complex_normal_of_node (e : π ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift π a e)] [AlgebraicGeometry.IsReduced Z]
    (hs : NodeSaturated D a π) (hd : 0 < topologicalKrullDim Z) :
    ∃ (_ : IsAffine Z) (_ : LocallyOfFiniteType π) (A : AtlasAction D a π)
      (M : NormalModification A), M.O = π.smoothLocus ∧
        Nonempty (Positive.Active.Part (M.complex e)) := by
  obtain ⟨ha, ht, _⟩ := node_affine_finiteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D a π (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift π a)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd, h₁, h₂]) hs
  obtain ⟨M, hM⟩ := A.normal_modification
  exact ⟨ha, ht, A, M, hM, M.exists_part e hd⟩

/-- The same construction for an actual cartesian presentation of a ground
field node. Positivity and reducedness over `ℂ` are conclusions, not inputs. -/
theorem complex_normal_baseChange {K : Type} [Field K] [CharZero K]
    {b₀ : Sp K ⟶ S} {Z₀ : Scheme.{0}} {z : Z₀ ⟶ Sp K} {α : Z₀ ⟶ D.U}
    (e : z ≫ b₀ = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    [AlgebraicGeometry.IsReduced Z₀] (hs : NodeSaturated D α z)
    (hd : 0 < topologicalKrullDim Z₀) {u : Z ⟶ Z₀} {i : K →+* ℂ}
    (sq : IsPullback u π z (Sp.map i)) :
    ∃ (_ : IsAffine Z) (_ : LocallyOfFiniteType π) (A : AtlasAction D (u ≫ α) π)
      (M : NormalModification A) (ec : π ≫ Sp.map i ≫ b₀ = (u ≫ α) ≫ D.p),
      M.O = π.smoothLocus ∧ Nonempty (Positive.Active.Part (M.complex ec)) := by
  obtain ⟨ha, _, _⟩ := node_affine_finiteType_baseChange e sq
  obtain ⟨ht, A, M, hM⟩ := normal_modification_baseChange e hs sq
  have ec : π ≫ Sp.map i ≫ b₀ = (u ≫ α) ≫ D.p := by
    rw [← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
  exact ⟨ha, ht, A, M, ec, hM, M.exists_part ec (positive_field_pullback sq hd)⟩

end Nodes

open NumberField ZeroJoin in
/-- Canonical complex fibre for the closed saturated node of a place chart.
Both projection properties come from the chart. The field map is the given
inclusion into `ℂ`, and the action lives on the actual pullback. -/
theorem complex_normal_of_chart {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U R B : Type} [CommRing U] [CommRing R] [CommRing B] [Algebra U R]
    {d w k : ℕ} (T : Chart D U R B d w k) {b₀ : Sp K ⟶ (placeOpen K s).toScheme}
    {Z₀ : Scheme.{0}} {z : Z₀ ⟶ Sp K} {α : Z₀ ⟶ D.U} (e : z ≫ b₀ = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z₀]
    (hs : NodeSaturated D α z) (hd : 0 < topologicalKrullDim Z₀) :
    let t := Sp.map (algebraMap K ℂ)
    let π := pullback.snd z t
    let a := pullback.fst z t ≫ α
    ∃ (_ : IsAffine (pullback z t)) (_ : LocallyOfFiniteType π) (A : AtlasAction D a π)
      (M : NormalModification A) (ec : π ≫ t ≫ b₀ = a ≫ D.p),
      M.O = π.smoothLocus ∧ Nonempty (Positive.Active.Part (M.complex ec)) := by
  obtain ⟨ha, ht⟩ := node_projection_of_chart T
  exact complex_normal_baseChange e hs hd (IsPullback.of_hasPullback z (Sp.map (algebraMap K ℂ)))

#print axioms analytic_saturatedConnected
#print axioms NormalModification.smooth_window
#print axioms NormalModification.positive
#print axioms NormalModification.affine
#print axioms NormalModification.isSFT
#print axioms NormalModification.complexGroupoid
#print axioms NormalModification.complexGroupoid_laws
#print axioms NormalModification.cartesian
#print axioms NormalModification.complex
#print axioms NormalModification.part_base
#print axioms NormalModification.exists_part
#print axioms NormalModification.part_cartesian
#print axioms NormalModification.part_geometry
#print axioms NormalModification.part_smooth_window
#print axioms NormalModification.ret_boundary_action
#print axioms complex_normal_of_node
#print axioms complex_normal_baseChange
#print axioms complex_normal_of_chart

end
end Positive.Whole
