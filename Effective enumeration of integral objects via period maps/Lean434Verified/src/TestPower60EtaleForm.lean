import TestPower60EtaleFormBasis
import TestWall58Pull

/-! Pullback of a rational differential form through a finite étale cover.
The coefficients are those of the given OAI divisor, not just a linear equivalence class. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55 OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

namespace EtaleForm

section Valuation
variable (X : ComplexVariety) (hn : X.IsNormal) (E : PrimeDivisor X.scheme)
local notation "R" => X.scheme.presheaf.stalk (Subtype.val E)
local notation "K" => X.scheme.functionField

include hn in
lemma in_stalk (t : K) (ht : t ≠ 0) :
    (∃ a : R, algebraMap R K a = t) ↔ 0 ≤ X.scheme.ord t E.1 := by
  have : IsIntegrallyClosed R := hn _
  constructor
  · rintro ⟨a,rfl⟩
    have ha : a ≠ 0 := fun h ↦ ht (by rw [h, map_zero])
    rw [ord_local X _ E.2 ha]
    positivity
  · exact exists_stalk_element_of_ord_nonneg X.scheme E.1 E.2 _ ht

include hn in
lemma realizes_order (m : ℤ) : ∃ u : Kˣ, X.scheme.ord u.val E.1 = m := by
  have : IsIntegrallyClosed R := hn _
  have : IsDiscreteValuationRing R := dvr_stalk_of_normal_codimOne X.scheme E.1 E.2
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  let v := algebraMap R K a
  have hv : v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha.ne_zero
  have h1 : X.scheme.ord v E.1 = 1 :=
    (X.scheme.ord_eq_iff E.2 hv).mpr (Ring.ordFrac_irreducible ha)
  refine ⟨Units.mk0 (v ^ m) (zpow_ne_zero m hv), ?_⟩
  change X.scheme.ord (v ^ m) E.1 = m
  rw [ord_zpow _ _ hv, h1, mul_one]
end Valuation

variable (Y W : ComplexVariety) (p : W.scheme ⟶ Y.scheme) [Etale p]
    (hs : W.structural = p ≫ Y.structural)
local instance dom : IsDominant p := dominant p
local notation "K" => Y.scheme.functionField
local notation "L" => W.scheme.functionField

/-- The induced homomorphism on rational functions, over the given complex structures. -/
def fieldMap : K →ₐ[ℂ] L :=
  { functionFieldPullback p with
    commutes' := by
      intro a
      change functionFieldPullback p
        (algebraMap ℂ (Y.scheme.presheaf.stalk (genericPoint Y.scheme)) a) =
        algebraMap ℂ (W.scheme.presheaf.stalk (genericPoint W.scheme)) a
      rw [field_eq, scalar_eq, scalar_eq, hs]
      exact (p.spFn_comp Y.structural a).symm }

lemma etale_stalk (x : W.scheme) : (p.stalkMap x).hom.FormallyEtale := by
  let R := Y.scheme.presheaf.stalk (p x)
  let S := W.scheme.presheaf.stalk x
  let : Algebra R S := (p.stalkMap x).hom.toAlgebra
  have : Algebra.FormallySmooth R S :=
    (Scheme.Hom.mem_smoothLocus (f := p) (x := x)).mp (by rw [p.smoothLocus_eq_top]; trivial)
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap p x
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth (R := R) (A := S)

variable [Smooth Y.structural]

/-- Compatible bases at a point and at the two generic points. Both vertical
maps are localizations; the horizontal stalk map is formally étale. -/
lemma compatible (x : W.scheme) (d : ℕ) :
    let R := Y.scheme.presheaf.stalk (p x)
    let S := W.scheme.presheaf.stalk x
    ∃ (n : ℕ) (b : Module.Basis (Fin n) R Ω[R⁄ℂ]) (c : Module.Basis (Fin n) S Ω[S⁄ℂ])
      (B : Module.Basis (Fin n) K Ω[K⁄ℂ]) (C : Module.Basis (Fin n) L Ω[L⁄ℂ]),
      (∀ I, act d (IsScalarTower.toAlgHom ℂ R K) (b.exteriorPower d I) = B.exteriorPower d I) ∧
      (∀ I, act d (IsScalarTower.toAlgHom ℂ S L) (c.exteriorPower d I) = C.exteriorPower d I) ∧
      ∀ I, act d (fieldMap Y W p hs) (B.exteriorPower d I) = C.exteriorPower d I := by
  intro R S
  let i := IsScalarTower.toAlgHom ℂ R K
  let j := IsScalarTower.toAlgHom ℂ S L
  let q := fieldMap Y W p hs
  let a : R →ₐ[ℂ] S :=
    { (p.stalkMap x).hom with
      commutes' := by
        intro z
        apply IsFractionRing.injective S L
        change algebraMap S L (p.stalkMap x (algebraMap ℂ R z)) = _
        have eq (r : R) : q (algebraMap R K r) = algebraMap S L (p.stalkMap x r) :=
          functionFieldPullback_stalk p x r
        rw [← eq, ← IsScalarTower.algebraMap_apply ℂ R K, q.commutes,
          ← IsScalarTower.algebraMap_apply ℂ S L] }
  have sq : q.comp i = j.comp a := AlgHom.ext (functionFieldPullback_stalk p x)
  obtain ⟨n, ⟨b⟩⟩ := stalk_basis Y (p x)
  obtain ⟨c,hc⟩ := transport a (etale_stalk Y W p x) b d
  obtain ⟨B,hB⟩ := localize_basis Y (p x) b d
  obtain ⟨C,hC⟩ := localize_basis W x c d
  refine ⟨n,b,c,B,C,hB,hC,?_⟩
  intro I
  change act d q (B.exteriorPower d I) = C.exteriorPower d I
  rw [← hB, ← hC, ← hc, act_comp, act_comp, sq]

lemma pull_ne_zero {d : ℕ} (ω : RationalTopForms Y d) (h : ω ≠ 0) :
    act d (fieldMap Y W p hs) ω ≠ 0 := by
  obtain ⟨_,_,_,B,C,_,_,hBC⟩ := compatible Y W p hs (genericPoint W.scheme) d
  intro he
  apply h
  apply (B.exteriorPower d).repr.injective
  ext I
  have e := coord_act _ B C hBC ω I
  rw [he, map_zero, Finsupp.zero_apply] at e
  rw [map_zero, Finsupp.zero_apply]
  exact (fieldMap Y W p hs).injective (e.symm.trans (map_zero (fieldMap Y W p hs)).symm)

variable [IsFinite p]

/-- Compare the two lattices after scaling by functions of equal order.
The upstairs multiplier is arbitrary, not necessarily a pullback. -/
lemma regular_same_order {d : ℕ} (ω : RationalTopForms Y d) (F : PrimeDivisor W.scheme)
    (u : Kˣ) (v : Lˣ) (he : Y.scheme.ord u.val (p F.1) = W.scheme.ord v.val F.1) :
    RegularAt W d F.1 (v.val • act d (fieldMap Y W p hs) ω) ↔
      RegularAt Y d (p F.1) (u.val • ω) := by
  have hY : Y.IsNormal := normal_of_smooth Y.structural
  have hW : W.IsNormal := normal_of_smooth (p ≫ Y.structural)
  obtain ⟨_,b,c,B,C,hB,hC,hBC⟩ := compatible Y W p hs F.1 d
  rw [regular_coords W _ c C hC, regular_coords Y _ b B hB]
  refine forall_congr' fun I ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    coord_act _ B C hBC]
  let t := (B.exteriorPower d).repr ω I
  by_cases ht : t = 0
  · dsimp only [t] at ht
    simp only [ht, map_zero, mul_zero]
    exact iff_of_true ⟨0, map_zero _⟩ ⟨0, map_zero _⟩
  have hq : functionFieldPullback p t ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldPullback p).injective).mpr ht
  change (∃ a, algebraMap (W.scheme.presheaf.stalk F.1) L a = v.val * functionFieldPullback p t) ↔
    ∃ a, algebraMap (Y.scheme.presheaf.stalk (down p F).1) K a = u.val * t
  rw [in_stalk W hW F _ (mul_ne_zero v.ne_zero hq),
    in_stalk Y hY (down p F) _ (mul_ne_zero u.ne_zero ht),
    W.scheme.ord_mul v.ne_zero hq, Y.scheme.ord_mul u.ne_zero ht,
    ord_etale hY hW p F t ht, ← he]
  rfl

end EtaleForm

variable (Y W : ComplexVariety) [Smooth Y.structural] (p : W.scheme ⟶ Y.scheme)
    [IsFinite p] [Etale p] (hs : W.structural = p ≫ Y.structural)
    {d : ℕ} {ω : RationalTopForms Y d} {KY : WeilDivisor Y.scheme}

/-- The literal pullback of the form has the literal coefficient pullback of its divisor. -/
theorem etale_form_pullback (hKY : IsDivisorOfForm Y d ω KY) :
    IsDivisorOfForm W d (act d (EtaleForm.fieldMap Y W p hs) ω) (lift p KY) := by
  refine ⟨EtaleForm.pull_ne_zero Y W p hs ω hKY.1, ?_⟩
  intro F v
  obtain ⟨u,hu⟩ := EtaleForm.realizes_order Y (normal_of_smooth Y.structural) (down p F)
    (W.scheme.ord v.val F.1)
  rw [EtaleForm.regular_same_order Y W p hs ω F u v hu, lift_apply]
  exact (hKY.2 (down p F) u).trans (by rw [hu])

include hs in
/-- No numerical dimension assumption is necessary for the OAI regularity test. -/
theorem etale_form (hKY : IsDivisorOfForm Y d ω KY) :
    ∃ η, IsDivisorOfForm W d η (lift p KY) :=
  ⟨_, etale_form_pullback Y W p hs hKY⟩

#print axioms etale_form_pullback
#print axioms etale_form
end Q478.Power60
