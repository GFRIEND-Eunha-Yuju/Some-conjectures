import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-! The highest stupid cut, including naturality for a change of site.
No degeneration is used here. -/
noncomputable section
namespace Q478.Top60
open OAI.NumberTheory.Transcendence Function
set_option autoImplicit false

variable {S T : Site} {X : CxSh S} {Y : CxSh T} {d : ℤ}

/-- Unlike the projection from an arbitrary stupid cut, the projection
from the highest cut is a quasi-isomorphism, already on stalks. -/
lemma proj_qiso (h : X.IsLE d) : (CxSh.cut.proj X d).Qiso := by
  intro p
  rw [CxSh.cut.proj_app]
  apply Cx.Hom.qiso_of_bijective
  intro i
  rcases lt_trichotomy i d with hi | rfl | hi
  · exact Cx.bijective_of_subsingletons _ (Cx.cut.isGE i hi) (Cx.single.isGE i hi)
  · exact Cx.cut.proj_bijective
  · exact Cx.bijective_of_subsingletons _ ((X.cut d).isLE_cx h p i hi) (Cx.single.isLE i hi)

/-- The actual comparison to ordinary sheaf cohomology in degree `q`. -/
def topEquiv (h : X.IsLE d) (q : ℤ) :
    (X.cut d).cx.Rsections.H (q+d) ≃+ (X.term d).H q :=
  (AddEquiv.ofBijective _ ((proj_qiso h).rg (q+d))).trans
    ((X.term d).shiftEquiv (i := q) (m := d) rfl)

lemma topEquiv_natural (f : X.Arrow Y) (h : X.IsLE d) (k : Y.IsLE d) (q : ℤ) (x) :
    (f.term d).H q (topEquiv h q x) =
      topEquiv k q ((f.restrict (CxSh.cut.mapsTo f d)).rg.H (q+d) x) := by
  have e := congrArg CxSh.Arrow.rg (CxSh.cut.naturality f d)
  rw [CxSh.Arrow.rg_comp, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow,
    CxSh.Hom.rg_arrow] at e
  change (f.term d).H q ((X.term d).shiftEquiv (i := q) (m := d) rfl
    ((CxSh.cut.proj X d).rg.H (q+d) x)) = _
  rw [← AbSh.Arrow.shiftEquiv, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    e, Cx.Hom.comp_H]
  rfl

end Q478.Top60
