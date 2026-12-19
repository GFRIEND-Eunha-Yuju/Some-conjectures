import TestThick60Stalk
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-! # Rank-one maps cut out by a label

The coefficient ideal, not merely its support, is preserved by arbitrary
pullback. Injectivity is then checked on the *new* stratum by regularity of
its own Cartier equation. No flatness of the stratum inclusion is needed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 650000

section Coefficient
variable {R D C : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup C] [Module R C] (e : Module.Basis Unit R D) (b : Module.Basis Unit R C)

private lemma expand_one (a : D) : e.coord () a • e () = a := by
  simpa [Module.Basis.coord_apply] using e.sum_repr a

private lemma coord_one (r : R) : e.coord () (r • e ()) = r := by
  rw [map_smul]
  simp [Module.Basis.coord_apply]

private lemma mem_product (J : Ideal R) (z : C) :
    z ∈ J • (⊤ : Submodule R C) ↔ b.coord () z ∈ J := by
  have le : J • (⊤ : Submodule R C) ≤ Submodule.comap (b.coord ()) J := by
    refine Submodule.smul_le.mpr fun r hr a _ ↦ ?_
    rw [Submodule.mem_comap, map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  refine ⟨fun h ↦ le h,fun h ↦ ?_⟩
  rw [← expand_one b z]
  exact Submodule.smul_mem_smul h Submodule.mem_top

private lemma mem_image (f : D →ₗ[R] C) (r : R) (he : f (e ()) = r • b ()) (z : C) :
    z ∈ LinearMap.range f ↔ b.coord () z ∈ Ideal.span {r} := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    rw [← expand_one e a, map_smul, he, smul_smul, coord_one]
    exact dvd_mul_left _ _
  · rintro ⟨s,hs⟩
    refine ⟨s • e (), ?_⟩
    rw [map_smul,he,smul_smul,mul_comm,← hs,expand_one]

private lemma coeff_ideal (f : D →ₗ[R] C) (J : Ideal R)
    (h : LinearMap.range f = J • (⊤ : Submodule R C)) :
    ∃ r : R, J = Ideal.span {r} ∧ f (e ()) = r • b () := by
  let r := b.coord () (f (e ()))
  have he : f (e ()) = r • b () := (expand_one b _).symm
  refine ⟨r, ?_,he⟩
  ext s
  have k := mem_image e b f r he (s • b ())
  rw [h,mem_product b,coord_one] at k
  exact k

private lemma coeff_inj (f : D →ₗ[R] C) (r : R) (he : f (e ()) = r • b ())
    (hr : r ∈ R⁰) : Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  have hs := congrArg (b.coord ()) ha
  rw [← expand_one e a, map_smul, he, smul_smul, coord_one, map_zero] at hs
  rw [← expand_one e a, (mem_nonZeroDivisors_iff.mp hr).2 _ hs, zero_smul]
end Coefficient

variable {X Y : Scheme.{0}} {M N : ModSh.{0,0,0} X.𝒪} {I : X.IdealSheafData} {f : M.Hom N}

/-- In rank-one stalk bases the coefficient of `f` generates exactly `I`.
The coefficient need not be regular for the base change assertion. -/
def LabelMap (I : X.IdealSheafData) (f : M.Hom N) : Prop :=
  ∀ x : X, ∃ (e : Module.Basis Unit (X.𝒪 x) (M x)) (b : Module.Basis Unit (X.𝒪 x) (N x))
    (r : X.Os x), I.stalk x = Ideal.span {r} ∧ f x (e ()) = r • b ()

/-- Multiples of a stalk ideal in a sheaf, using the `ModSh` ring presentation. -/
abbrev labelPart (N : ModSh.{0,0,0} X.𝒪) (x : X) (J : Ideal (X.𝒪 x)) :=
  J • (⊤ : Submodule (X.𝒪 x) (N x))

namespace LabelMap

theorem of_range (hm : ∀ x, M.FreeAt x Unit) (hn : ∀ x, N.FreeAt x Unit)
    (h : ∀ x, f.range x = labelPart N x (I.stalk x)) : LabelMap I f := by
  intro x
  obtain ⟨e⟩ := (hm x).exists_basis
  obtain ⟨b⟩ := (hn x).exists_basis
  exact ⟨e,b,coeff_ideal e b (f x) (I.stalk x) (h x)⟩

theorem range_eq (h : LabelMap I f) (x : X) :
    f.range x = labelPart N x (I.stalk x) := by
  obtain ⟨e,b,r,hr,he⟩ := h x
  apply Submodule.ext
  intro z
  rw [ModSh.Hom.range_stalk,labelPart,mem_product b,hr]
  exact mem_image e b (f x) r he z

/-- In particular this applies at the next step of a flag of closed strata. -/
theorem pull (h : LabelMap I f) (i : Y ⟶ X) :
    LabelMap (I.comap i) (i.map𝒪.pullHom f) := by
  intro y
  obtain ⟨e,b,r,hr,he⟩ := h (i y)
  refine ⟨(i.map𝒪.isBC_unitMod M y).basis e, (i.map𝒪.isBC_unitMod N y).basis b,
    i.mapOs y r, ?_, ?_⟩
  · rw [stalk_comap,hr,Ideal.map_span,image_singleton]
  · rw [IsBC.basis_apply, IsBC.basis_apply, i.map𝒪.pullHom_unitMod, he,
      LinearMap.map_smulₛₗ]
    rfl

theorem injective (h : LabelMap I f) (hc : I.IsCartier) (x : X) : Injective (f x) := by
  obtain ⟨e,b,r,hr,he⟩ := h x
  exact coeff_inj e b (f x) r he ((hc.principal x).of_le_span hr.le)
end LabelMap

#print axioms LabelMap.of_range
#print axioms LabelMap.range_eq
#print axioms LabelMap.pull
#print axioms LabelMap.injective
end Q478.Power60
