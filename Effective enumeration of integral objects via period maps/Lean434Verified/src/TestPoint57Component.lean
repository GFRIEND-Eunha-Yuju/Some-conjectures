import TestPoint57ComponentRestrict
import ComponentHorizontal
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # The normal component through a point and the whole analytic fibre

Neither connectedness of the original base nor membership in the parameter
open is assumed. In particular the fibre comparison works at exceptional points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5000
namespace Positive.Point57
variable {X I : Scheme.{0}}

/-- The entire connected component through `x`, as an open of `X`. -/
def component (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (hn : nnNormal X) (x : X) : X.Opens := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨irreducibleComponent x, (Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1)
    (irreducibleComponent_mem_irreducibleComponents x)).2⟩

theorem component_spec (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] [IsAffine X]
    (hn : nnNormal X) (x : X) :
    let C := component π hn x
    x ∈ C ∧ (C : Set X) = connectedComponent x ∧ IsClopen (C : Set X) ∧
      IsClosedImmersion C.ι ∧ ConnectedSpace C.toScheme ∧ IsAffine C.toScheme ∧
      IsSFT (C.ι ≫ π) ∧ nnNormal C.toScheme := by
  intro C
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have mem : x ∈ C := mem_irreducibleComponent
  have hc : (C : Set X) ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have cl := Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1) hc
  have ci : IsClosedImmersion C.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι]; exact cl.1)
  have : IrreducibleSpace C.toScheme := isIrreducible_iff_irreducibleSpace.mp hc.1
  have af := isAffine_of_isAffineHom C.ι
  refine ⟨mem, (Scheme.connectedComponent_eq (X := X) (fun z ↦ (hn z).1) hc mem).symm,
    cl, ci, inferInstance, af, ?_, Active.nnNormal_of_open C.ι hn⟩
  exact (isSFT_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

variable {π : X ⟶ Sp ℂ} {s : (Sp ℂ).pt ℂ}

private theorem mem_open_an (C : X.Opens) (x : π.An s) (hx : x.val.support ∈ C) :
    x ∈ range (C.ι.an (π' := π) rfl) := by
  rw [Scheme.Hom.range_an_support, Scheme.Opens.range_ι]
  exact hx

/-- The unique complex point over `x` in the chosen open. -/
def liftPoint (C : X.Opens) (x : π.An s) (hx : x.val.support ∈ C) : (C.ι ≫ π).An s :=
  (mem_open_an C x hx).choose

@[simp] theorem liftPoint_an (C : X.Opens) (x : π.An s) (hx : x.val.support ∈ C) :
    C.ι.an (π' := π) rfl (liftPoint C x hx) = x := (mem_open_an C x hx).choose_spec

@[simp] theorem liftPoint_support (C : X.Opens) (x : π.An s) (hx : x.val.support ∈ C) :
    C.ι (liftPoint C x hx).val.support = x.val.support :=
  congrArg (fun t : π.An s ↦ t.val.support) (liftPoint_an C x hx)

/-- The centre is outside the new parameter open exactly when it was outside the old one. -/
theorem liftPoint_mem_range (i : I ⟶ X) (C : X.Opens) (x : π.An s) (hx : x.val.support ∈ C) :
    (liftPoint C x hx).val.support ∈ range (i ∣_ C) ↔ x.val.support ∈ range i := by
  have e : range (i ∣_ C) = C.ι ⁻¹' range i := by
    simpa only [preimage_univ, image_univ] using
      Scheme.image_preimage_eq_of_isPullback (isPullback_morphismRestrict i C).flip Set.univ
  rw [e, Set.mem_preimage, liftPoint_support]

variable {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    (hp : P.Resolves i π p) (C : X.Opens)

/-- Commutativity on complex points, not just on their support. -/
theorem restrict_an_comm (z : (restrictModel hp C).π.An s) :
    p.an hp.over ((p ⁻¹ᵁ C).ι.an (π' := P.π) rfl z) =
      C.ι.an (π' := π) rfl ((p ∣_ C).an (restrict_resolves hp C).over z) := by
  apply Subtype.ext
  change p.pt ((p ⁻¹ᵁ C).ι.pt z.val) = C.ι.pt ((p ∣_ C).pt z.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, morphismRestrict_ι]

/-- Homeomorphism of the actual analytic fibres, induced by the inclusion of
`p ⁻¹ᵁ C`. In particular it is not an identification of supports only. -/
def restrictFiber (x : π.An s) (hx : x.val.support ∈ C) :
    ↥((p ∣_ C).an (restrict_resolves hp C).over ⁻¹' {liftPoint C x hx}) ≃ₜ
      ↥(p.an hp.over ⁻¹' {x}) := by
  let b := (p ⁻¹ᵁ C).ι.an (π' := P.π) (s := s) rfl
  let q := (p ∣_ C).an (s := s) (restrict_resolves hp C).over
  have mem (z : ↥(q ⁻¹' {liftPoint C x hx})) : b z.val ∈ p.an hp.over ⁻¹' {x} := by
    change p.an hp.over (b z.val) = x
    rw [show p.an hp.over (b z.val) = C.ι.an (π' := π) rfl (q z.val) from restrict_an_comm hp C _,
      show q z.val = liftPoint C x hx from z.property, liftPoint_an]
  have emb : IsEmbedding b := (p ⁻¹ᵁ C).ι.isEmbedding_an rfl
  refine ((emb.comp IsEmbedding.subtypeVal).codRestrict _ mem).toHomeomorphOfSurjective ?_
  intro a
  have eq : p.an hp.over a.val = x := a.property
  have ha : a.val.val.support ∈ p ⁻¹ᵁ C := by
    change (p.an hp.over a.val).val.support ∈ C
    rw [eq]; exact hx
  obtain ⟨z,hz⟩ : a.val ∈ range b := mem_open_an (p ⁻¹ᵁ C) a.val ha
  have hq : q z = liftPoint C x hx := by
    apply (C.ι.isEmbedding_an (π' := π) (s := s) rfl).injective
    rw [liftPoint_an]
    exact (restrict_an_comm hp C z).symm.trans ((congrArg (p.an hp.over) hz).trans eq)
  exact ⟨⟨z,hq⟩,Subtype.ext hz⟩

@[simp] theorem restrictFiber_apply (x : π.An s) (hx : x.val.support ∈ C)
    (z : ↥((p ∣_ C).an (restrict_resolves hp C).over ⁻¹' {liftPoint C x hx})) :
    (restrictFiber hp C x hx z).val = (p ⁻¹ᵁ C).ι.an (π' := P.π) rfl z.val := rfl

#print axioms component
#print axioms component_spec
#print axioms liftPoint
#print axioms liftPoint_an
#print axioms liftPoint_support
#print axioms liftPoint_mem_range
#print axioms restrict_an_comm
#print axioms restrictFiber
#print axioms restrictFiber_apply
end Positive.Point57
