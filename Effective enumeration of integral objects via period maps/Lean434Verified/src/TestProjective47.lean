import WholeComplexPlace

/-! # Descent for projective modifications in §§3 and 6

Keep the full cover over the exceptional fibres. In contrast to relative
normalization, the modification can have positive-dimensional fibres.
No finiteness of the modification, second resolution, or compatibility
of analytic data with automorphisms of the complex field is needed. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External Positive.PlaceFiber
namespace Positive.Whole
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z}

/-- Exactly the part of `AtlasCertificate` before the finite étale cover.
The isomorphism is required on a saturated dense open, not on the whole base. -/
structure ProjectiveModel (A : AtlasAction D α z) where
  N : Scheme.{0}
  p : N ⟶ Z
  m : ℕ
  pos : 0 < m
  c : N ⟶ PSpace (Fin m)
  closed : IsClosedImmersion (prod.lift p c)
  action : AtlasAction D (p ≫ α) (p ≫ z)
  equivariant : action.Equivariant A p
  O : Z.Opens
  stable : A.Saturated O
  dense : Dense (O : Set Z)
  iso : IsIso (p ∣_ O)

namespace ProjectiveModel
variable (M : ProjectiveModel A)

/-- Properness follows from the coordinates, with no assumption on the fibres. -/
theorem proper : IsProper M.p := by
  have := M.closed
  rw [← prod.lift_fst M.p M.c]
  infer_instance

variable [NumberField K]
local notation "p" => M.p


/-- Geometric patch on this particular model, after extension to the algebraic closure. -/
def Geometric : Prop :=
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  GeometricPatch (M.action.baseChange s) (pullback.fst (p ≫ z) (jointBase K) ⁻¹ᵁ (p ⁻¹ᵁ M.O))

omit [NumberField K] in
/-- Assemble a certificate at any extension carrying the descended patch.
The projection of the modification stays equivariant on all test schemes. -/
theorem assemble {F : IntermediateField ℚ ℂ} {t : Sp F ⟶ Sp K} {ZF NF : Scheme.{0}}
    {u : ZF ⟶ Z} {v : NF ⟶ M.N} {zF : ZF ⟶ Sp F} {pF : NF ⟶ ZF}
    (sz : IsPullback u zF z t) (sn : IsPullback v pF p u)
    {H : AtlasAction D (pF ≫ u ≫ α) (pF ≫ zF)}
    (hv : (H.compBase t).Equivariant M.action v) (h : FieldPatch H (v ⁻¹ᵁ (p ⁻¹ᵁ M.O))) :
    AtlasCertificate (A.baseChange sz) := by
  obtain ⟨hc,hp,hs,hd,hi⟩ := modification_baseChange_of_equivariant sz sn M.closed
    M.equivariant M.stable M.dense M.iso (A.baseChange_equivariant sz) hv
  obtain ⟨V,q,hq,he,hu,C,hC,U,hne,hU,hle,W,hsm,hint,hgi,e,hdim,hsec,g,hg,hInv,eg⟩ := h
  refine ⟨NF,pF,M.m,M.pos,v ≫ M.c,hc,H,hp,u ⁻¹ᵁ M.O,hs,hd,hi,
    V,q,hq,he,hu,C,hC,U,hU,hne,?_,W.X,W.π,hsm,hint,hgi,e,hdim,hsec,g,hg,?_,hInv⟩
  · rintro _ ⟨x,rfl⟩
    change (pF ≫ u) (q (U.ι x)) ∈ M.O
    rw [← sn.w]
    exact hle x.property
  · simpa only [Category.assoc] using eg

/-- No normalization comparison theorem is needed here: pull back the
specified modification rather than normalizing a second time. -/
theorem certificate_of_geometric [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact z] [QuasiSeparated z] [LocallyOfFiniteType z] (h : M.Geometric) :
    HasAtlasCertificate D α z := by
  have := M.proper
  have s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  obtain ⟨F,hF,k,d⟩ := descend_geometric_patch s (M.action.baseChange_equivariant s)
    (p ⁻¹ᵁ M.O) h
  let t := Sp.map (IntermediateField.inclusion k).toRingHom
  let u := pullback.fst z t
  let pF := pullback.snd p u
  have sz := IsPullback.of_hasPullback z t
  have sn := IsPullback.of_hasPullback p u
  have e : pullback.fst p u ≫ p ≫ α = pF ≫ u ≫ α := by rw [← Category.assoc,sn.w,Category.assoc]
  obtain ⟨H,hv,hp⟩ := d F le_rfl (sn.paste_vert sz) e
  exact ⟨F,hF,k,_,_,_,sz,_,M.assemble sz sn hv hp⟩

/-- First pull back the specified model to the algebraic closure, then to ℂ. -/
def Complex : Prop :=
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  let v := pullback.fst (p ≫ z) (jointBase K)
  let t := pullback.snd (p ≫ z) (jointBase K)
  let d := Sp.map (algebraMap qbar ℂ)
  ComplexWindow ((M.action.baseChange s).baseChange (IsPullback.of_hasPullback t d))
    (pullback.fst t d ⁻¹ᵁ (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)))

section Specialize
variable [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
    [IsAffineHom z] [LocallyOfFiniteType z]

theorem geometric_of_complex (e : z ≫ b = α ≫ D.p) (h : M.Complex) : M.Geometric := by
  have := M.proper
  have : IsSFT (p ≫ z) := {}
  let N : SchFT qbar := ⟨_,pullback.snd (p ≫ z) (jointBase K)⟩
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  let v := pullback.fst (p ≫ z) (jointBase K)
  have ea : (v ≫ p ≫ α) ≫ D.p = N.π ≫ jointBase K ≫ b := by
    rw [Category.assoc,Category.assoc,← e,← Category.assoc p,← Category.assoc,s.w,Category.assoc]
  exact geometric_of_complex_patch (Z := N) ea (M.action.baseChange s) (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)) h

theorem certificate_of_complex (e : z ≫ b = α ≫ D.p) (h : M.Complex) :
    HasAtlasCertificate D α z := M.certificate_of_geometric (M.geometric_of_complex e h)

end Specialize

/-- Independence of the specified cartesian model over the complex inclusion. -/
theorem complex_iff_cartesian {Y : Scheme.{0}} {v : Y ⟶ M.N}
    {ρ : Y ⟶ Sp ℂ} {c : Y ⟶ D.U} (C : AtlasAction D c ρ)
    (sv : IsPullback v ρ (p ≫ z) (Sp.map (algebraMap K ℂ)))
    (hv : (C.compBase (Sp.map (algebraMap K ℂ))).Equivariant M.action v) :
    M.Complex ↔ ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)) := by
  let d := Sp.map (algebraMap qbar ℂ)
  let u := pullback.fst (p ≫ z) (jointBase K)
  let t := pullback.snd (p ≫ z) (jointBase K)
  let w := pullback.fst t d
  let r := pullback.snd t d
  have s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  have f := IsPullback.of_hasPullback t d
  let B := M.action.baseChange s
  let E := B.baseChange f
  have h : IsPullback (w ≫ u) r (p ≫ z) (Sp.map (algebraMap K ℂ)) := by
    rw [← complex_joint K]; exact f.paste_horiz s
  have he : (E.compBase (Sp.map (algebraMap K ℂ))).Equivariant M.action (w ≫ u) := by
    intro P l x y hxy
    simp only [← Category.assoc]
    exact M.action.baseChange_equivariant s (B.baseChange_equivariant f hxy)
  have hi := ComplexWindow.cartesian_iff h sv he hv (p ⁻¹ᵁ M.O)
  rw [Scheme.Hom.comp_preimage w u] at hi
  exact hi

/-- A cartesian presentation at any place suffices. Transport only the
algebraic window along the complex field automorphism. -/
theorem complex_of_place {ρ : K →+* ℂ} {Y : Scheme.{0}} {v : Y ⟶ M.N}
    {π : Y ⟶ Sp ℂ} {a : Y ⟶ D.U} {C : AtlasAction D a π}
    (s : IsPullback v π (p ≫ z) (Sp.map ρ))
    (hv : (C.compBase (Sp.map ρ)).Equivariant M.action v)
    (h : ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ M.O))) : M.Complex := by
  obtain ⟨e,he⟩ := extend_complex K ρ
  change e.hom ≫ Sp.map (algebraMap K ℂ) = Sp.map ρ at he
  have sv : IsPullback v (π ≫ e.hom) (p ≫ z) (Sp.map (algebraMap K ℂ)) := by
    exact s.of_iso (.refl _) (.refl _) e (.refl _) (by simp) (by simp) (by simp) (by simp [he])
  exact (M.complex_iff_cartesian (C.compBase e.hom) sv hv).mpr (h.postiso e)

/-- No comparison action is needed in the canonical cartesian model. -/
def AtPlace (ρ : K →+* ℂ) : Prop :=
  let s := IsPullback.of_hasPullback (p ≫ z) (Sp.map ρ)
  ComplexWindow (M.action.baseChange s)
    (pullback.fst (p ≫ z) (Sp.map ρ) ⁻¹ᵁ (p ⁻¹ᵁ M.O))

variable [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
    [IsAffineHom z] [LocallyOfFiniteType z]

theorem certificate_of_place (e : z ≫ b = α ≫ D.p) (ρ : K →+* ℂ) (h : M.AtPlace ρ) :
    HasAtlasCertificate D α z := by
  let s := IsPullback.of_hasPullback (p ≫ z) (Sp.map ρ)
  exact M.certificate_of_complex e
    (M.complex_of_place s (M.action.baseChange_equivariant s) h)

end ProjectiveModel
#print axioms ProjectiveModel.proper
#print axioms ProjectiveModel.assemble
#print axioms ProjectiveModel.certificate_of_geometric
#print axioms ProjectiveModel.geometric_of_complex
#print axioms ProjectiveModel.complex_iff_cartesian
#print axioms ProjectiveModel.complex_of_place
#print axioms ProjectiveModel.certificate_of_place
end
end Positive.Whole
