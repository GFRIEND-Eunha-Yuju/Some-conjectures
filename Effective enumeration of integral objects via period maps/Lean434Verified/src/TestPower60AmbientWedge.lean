import TestPower60AmbientWedgeForms
import TestTop60Div
import TestFraction60Line

/-! The canonical line on a smooth complex variety, including nonproper ones.
The comparison remembers the rational frame of the supplied line model. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence Filter Topology
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Top60 Q478.Fraction60
open private coefficient_mem coefficient_surj from TestTop60Div
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 600000
attribute [local instance] fieldModule

namespace AmbientWedge
variable (W : ComplexVariety) {d : ℕ}

/-- The exterior power of the ordinary cotangent sheaf, not its log extension. -/
abbrev ordinary (d : ℕ) : ModSh.{0,0,0} W.scheme.𝒪 :=
  (cotangent.family W.structural).diff.omega.exterior d

/-- Pass through the de Rham term to evaluate in the given function field. -/
def evaluate (d : ℕ) (x : W.scheme) (u : ordinary W d x) : RationalTopForms W d :=
  realize W x d ((cotangent.family W.structural).diff.exteriorPiece d x u)

variable [Smooth W.structural] (hd : topologicalKrullDim W.scheme = d)
include hd

private lemma basis (x : W.scheme) :
    Nonempty (Module.Basis (Fin d) (W.scheme.presheaf.stalk x) Ω[W.scheme.presheaf.stalk x⁄ℂ]) := by
  let : Algebra ℂ (W.scheme.Os x) := W.stalkComplexAlgebra x
  obtain ⟨v,hv⟩ := (W.structural.smoothAt x).exists_chart
  have hc := (Sp.chart_iff.mp hv).2
  rw [W.structural.pt_ptOs_sp, Sp.toRingHom_pt, ← Q478.TheoremSeven.Cone55.scalar_eq W x] at hc
  exact ⟨hc.basis.reindex (finCongr (rank_at W hd x))⟩

/-- Division by the fixed rational form is regular as a map into the
rational-function sheaf; its image is exactly OAI's regularity test. -/
theorem coefficients {ω : RationalTopForms W d} (hω : ω ≠ 0) :
    ∃ f : (forms W d).Hom (ratSheaf W.scheme), (∀ x, Injective (f x)) ∧
      (∀ x u, (f x u : W.scheme.functionField) • ω = realize W x d u) ∧
      ∀ x (a : W.scheme.functionField), (∃ u, f x u = a) ↔ RegularAt W d x (a • ω) := by
  let p := genericPoint W.scheme
  let e := LinearEquiv.ofBijective _ ((pull_facts W p (basis W hd p).some).2 ω hω)
  let f : ∀ x, forms W d x →ₗ[W.scheme.𝒪 x] ratSheaf W.scheme x := fun x ↦
    { toFun := fun u ↦ e.symm (realize W x d u)
      map_add' := by intro u v; simp only [map_add]
      map_smul' := by
        intro a u
        rw [realize_smul,map_smul]
        exact (Algebra.smul_def (R := W.scheme.presheaf.stalk x) a (e.symm (realize W x d u))).symm }
  have hf : (forms W d).HomRegOn (ratSheaf W.scheme) Set.univ f := by
    intro x _ s hs
    exact (fieldGerms W.scheme).regAt_modSh.mpr
      ((realize_constant W hd x s hs).mono (fun _ h ↦ congrArg e.symm h))
  refine ⟨hf.hom,fun x ↦ e.symm.injective.comp (realize_injective W x d),
    fun x u ↦ e.apply_symm_apply (realize W x d u),?_⟩
  intro x a
  rw [realize_range]
  exact exists_congr (fun u ↦ e.symm_apply_eq)

/-- The codimension-one comparison extends at all points by normality.
The inverse sends a local rational function `a` to `a • ω`. -/
theorem divisor_equiv {ω : RationalTopForms W d} {K : WeilDivisor W.scheme}
    (hK : IsDivisorOfForm W d ω K) (hn : W.IsNormal) :
    ∃ e : (divMod W hn K).Equiv (ordinary W d),
      ∀ x u, evaluate W d x (e x u) = u.val • ω := by
  obtain ⟨f,hi,he,hr⟩ := coefficients W hd hK.1
  have h₁ := fun (E : PrimeDivisor W.scheme) (a : W.scheme.functionFieldˣ) ↦
    (hr E.1 a.val).trans (hK.2 E a)
  let g := f.codRestrict (divSub W hn K) (coefficient_mem W hn K f h₁)
  have hg (x) : Bijective (g x) := by
    refine ⟨fun _ _ h ↦ hi x (congrArg Subtype.val h),?_⟩
    obtain ⟨s,hs,hh⟩ := local_generator W hd x
    have hc : f x (s x) ≠ 0 := by
      intro hz
      have ez := hi x (hz.trans (map_zero _).symm)
      have hh' : (1 : W.scheme.Os x) = 0 := hh.self_of_nhds.1.injective
        ((one_smul _ _).trans (ez.trans (zero_smul _ _).symm))
      exact one_ne_zero hh'
    rintro ⟨b,hb⟩
    obtain ⟨u,hu⟩ := coefficient_surj W hn K f h₁ x s hs
      (hh.mono fun _ hy ↦ hy.1.surjective) hc b hb
    exact ⟨u,Subtype.ext hu⟩
  let e := ModSh.Equiv.ofBijective g hg
  let b := (cotangent.family W.structural).diff.exteriorPiece d
  refine ⟨e.symm.trans b.symm,fun x u ↦ ?_⟩
  change realize W x d (b x ((b x).symm ((e x).symm u))) = u.val • ω
  rw [LinearEquiv.apply_symm_apply, ← he]
  exact congrArg (fun a : divMod W hn K x ↦ a.val • ω) ((e x).apply_symm_apply u)

end AmbientWedge

variable {W : ComplexVariety} [Smooth W.structural] {d : ℕ}
  {ω : RationalTopForms W d} {K : WeilDivisor W.scheme} {c : Frames W} {L : W.scheme.Line}

/-- The specified line model is identified with the ordinary top exterior
power, with the coefficient fixed by its original system of equations. -/
theorem ambient_wedge_spec (hd : topologicalKrullDim W.scheme = d)
    (hK : IsDivisorOfForm W d ω K) (hL : Models W K c L) :
    ∃ e : L.toMod.Equiv (AmbientWedge.ordinary W d), ∀ x (a : W.scheme.𝒪 x),
      AmbientWedge.evaluate W d x (e x a) =
        (algebraMap (W.scheme.presheaf.stalk x) W.scheme.functionField a * (c x).val⁻¹) • ω := by
  have hn : W.IsNormal := OAI.NumberTheory.Vojta.Geometry.normal_of_smooth W.structural
  obtain ⟨e,he⟩ := hL.charts.basis hn
  have h : ∃ i : L.toMod.Equiv (divMod W hn K), ∀ x a, i x a = e x a := by
    refine ⟨{ stalk := e, good := Sheets.map_of_regAt ?_ },fun _ _ ↦ rfl⟩
    intro x s hs
    change (ratSheaf W.scheme).RegAt x (fun y ↦ (e y (s y)).val)
    apply (fieldGerms W.scheme).regAt_modSh.mpr
    change ∀ᶠ y in 𝓝 x, (e y (s y)).val = (e x (s x)).val
    simp only [he]
    exact (hL.regular x s).mp hs
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := AmbientWedge.divisor_equiv W hd hK hn
  refine ⟨i.trans j,fun x a ↦ ?_⟩
  exact (hj x (i x a)).trans (by rw [hi, he])

/-- Ambient canonical line, with no properness, projectivity, or pair data. -/
theorem ambient_wedge (hd : topologicalKrullDim W.scheme = d)
    (hK : IsDivisorOfForm W d ω K) (hL : Models W K c L) :
    Nonempty (L.toMod.Equiv ((cotangent.family W.structural).diff.omega.exterior d)) :=
  ⟨(ambient_wedge_spec hd hK hL).choose⟩

end Q478.Power60
