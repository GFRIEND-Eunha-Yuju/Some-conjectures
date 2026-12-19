import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities

/-! # Vanishing of algebraic one-forms on a curve of geometric genus zero -/

noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

namespace GenusForm40

private def sectionsEquiv {X : Scheme.{0}} {M N : ModSh.{0, 0, 0} X.𝒪}
    (e : M.Equiv N) : M.Sections ≃+ N.Sections where
  toFun := e.toHom.sections
  invFun := e.symm.toHom.sections
  left_inv s := by ext p; exact (e p).symm_apply_apply _
  right_inv s := by ext p; exact (e p).apply_symm_apply _
  map_add' := map_add _

variable (Y : SchFT ℂ)

/-- Relative algebraic differentials with the trivial log structures on both schemes. -/
abbrev algDiff := DiffSh.rel (LogSch.unitsMap Y.π).log

/-- The cotangent sheaf is `omega`, not `piece 1`. The latter has definitionally the
same sections as the degree-one term of the algebraic de Rham complex. -/
def cotangentTermOneEquiv :
    (cotangent Y.π).Sections ≃+ ((algDiff Y).cdga.cx.term 1).Sections :=
  sectionsEquiv (algDiff Y).gen

variable [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

/-- In rank one, the first exterior power identifies the cotangent sheaf with the
canonical line. Projectivity makes the space of sections finite-dimensional. -/
theorem cotangent_sections_subsingleton (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) : Subsingleton (cotangent Y.π).Sections := by
  have h : SmoothN Y.π 1 :=
    ⟨inferInstance, fun p ↦ by exact_mod_cast (Y.π.rdim_eq_dim p).trans dim⟩
  let e : (cotangent Y.π).Equiv (canonical Y.π).toMod :=
    (cotangent Y.π).exteriorOne.symm.trans h.cot.detEquiv
  have := finite_S Y.π (canonical Y.π).fp
  rw [hd, h0, Int.natCast_eq_zero, Module.finrank_zero_iff] at hz
  have : Subsingleton (canonical Y.π).toMod.Sections := hz
  exact (sectionsEquiv e).injective.subsingleton

/-- Every global regular algebraic one-form is zero. -/
theorem cotangent_section_eq_zero (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) (s : (cotangent Y.π).Sections) : s = 0 :=
  (cotangent_sections_subsingleton Y dim hz).elim s 0

/-- The same assertion for a family of germs regular at every point. -/
theorem cotangent_raw_eq_zero (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) (s : (cotangent Y.π).Raw)
    (hs : ∀ p, (cotangent Y.π).RegAt p s) : s = 0 := by
  have ht := cotangent_section_eq_zero Y dim hz (Sheets.mkGlobal _ s (Sheets.global_of_regAt hs))
  funext p
  exact congrArg (fun a ↦ a.app p ()) ht

/-- Vanishing in the degree-one term of the relative algebraic de Rham complex. -/
theorem term_one_sections_subsingleton (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) :
    Subsingleton ((algDiff Y).cdga.cx.term 1).Sections := by
  have := cotangent_sections_subsingleton Y dim hz
  exact (cotangentTermOneEquiv Y).surjective.subsingleton

end GenusForm40
