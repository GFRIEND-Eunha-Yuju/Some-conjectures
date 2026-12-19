import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDifferences
import OAI.NumberTheory.Vojta.Noetherian
import Mathlib.Tactic.Ring

/-! A two-direction Hilbert difference estimate. The two lines need not be
numerically proportional. We retain strict comparison on integral curves. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {r : ℤ} {A H : X.Line}

/-- Integral curve inequalities used only on successive smooth sections. -/
def More (A H : X.Line) (r : ℤ) : Prop := ∀ t : Numerical.Test X,
  r * degree (t.i.lineMap H) < degree (t.i.lineMap A)

theorem More.restrict (h : More A H r) (i : Y ⟶ X) [IsClosedImmersion i] :
    More (i.lineMap A) (i.lineMap H) r := by
  intro t
  have := t.closed
  have hh := h ⟨t.C,t.integral,t.dim,t.i ≫ i,inferInstance⟩
  simpa only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using hh

private def Mixed (π : X ⟶ Sp ℂ) (A H : X.Line) (d : ℕ) (r : ℤ) : Prop :=
  ∃ m n : ℤ, r*n < m ∧
    Leading d (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / A)) m ∧
    Leading d (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / H)) n

private theorem through_cut [IsProjective π] (ha : A.IsVeryAmple π)
    {i : Y ⟶ X} [IsClosedImmersion i] {s : X.Raw} (hc : Cut i A s)
    {L : X.Line} {n : ℤ} (h : Leading d (fun t : ℤ ↦ hd (i ≫ π) (i.lineMap A ^ t) -
      hd (i ≫ π) (i.lineMap A ^ t / i.lineMap L)) n) :
    Leading (d+1) (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / L)) n := by
  refine Leading.succ.mpr (h.congr ?_)
  filter_upwards [hc.eventually ha 1, hc.eventually ha L⁻¹] with t h₁ h₂
  rw [mul_one,map_zpow] at h₁
  rw [← div_eq_mul_inv, map_div,map_zpow,div_right_comm] at h₂
  rw [zpow_sub,zpow_one,← div_eq_mul_inv]
  omega

private def OnSmooth (d : ℕ) (X : Scheme.{0}) : Prop :=
  ∀ (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π], Numerical.Pure π (d+1) →
    ∀ A H : X.Line, A.IsVeryAmple π → ∀ r, More A H r → Mixed π A H d r

private theorem onSmooth_of_connected [Nonempty X] [TopologicalSpace.NoetherianSpace X]
    (h : ∀ (T : Scheme.{0}) [ConnectedSpace T], OnSmooth d T) : OnSmooth d X := by
  refine clopen_induction (OnSmooth d) h ?_
  intro T Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp A H ha r hm
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨m,n,hlt,hm₁,hn₁⟩ := hy _ (hp.pull j) _ _ (ha.pull_immersion j) r (hm.restrict j)
  obtain ⟨p,q,hl,hm₂,hn₂⟩ := hz _ (hp.pull i) _ _ (ha.pull_immersion i) r (hm.restrict i)
  refine ⟨m+p,n+q,by rw [mul_add]; exact add_lt_add hlt hl,?_,?_⟩
  · refine (hm₁.add hm₂).congr (.of_forall fun t ↦ ?_)
    rw [hd_split ρ j i hc,hd_split ρ j i hc]
    simp only [map_div,map_zpow]; omega
  · refine (hn₁.add hn₂).congr (.of_forall fun t ↦ ?_)
    rw [hd_split ρ j i hc,hd_split ρ j i hc]
    simp only [map_div,map_zpow]; omega

private theorem onSmooth (d : ℕ) (X : Scheme.{0}) [Nonempty X] : OnSmooth d X := by
  induction d generalizing X with
  | zero =>
    intro π _ _
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    refine onSmooth_of_connected (d := 0) ?_ π
    intro T _ ρ _ _ hp A H ha r hm
    have := ρ.isIntegral_of_smooth
    have hd : topologicalKrullDim T = 1 := by simpa using hp.dim
    have h := hm ⟨T,inferInstance,hd,𝟙 T,inferInstance⟩
    have hdeg (L : T.Line) : ∀ᶠ t : ℤ in atTop,
        Numerical.hd ρ (A ^ t) - Numerical.hd ρ (A ^ t / L) = degree L := by
      filter_upwards [eventually_degree ρ hd ha L⁻¹ L] with t ht
      rwa [← div_eq_mul_inv,div_mul_cancel] at ht
    exact ⟨degree A,degree H,by simpa only [Scheme.Hom.id_lineMap,MonoidHom.id_apply] using h,
      hdeg A,hdeg H⟩
  | succ d ih =>
    intro π _ _
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    refine onSmooth_of_connected (d := d+1) ?_ π
    intro T _ ρ _ _ hp A H ha r hm
    have := ρ.isIntegral_of_smooth
    obtain ⟨_,_,j,_,_,_,hy,_,hc⟩ := hyperplane ha hp
    obtain ⟨m,n,hl,h₁,h₂⟩ := ih _ _ hy _ _ (ha.pull_immersion j) _ (hm.restrict j)
    exact ⟨m,n,hl,through_cut ha hc h₁,through_cut ha hc h₂⟩

/-- Mixed leading coefficients, without a Picard-rank or proportionality restriction. -/
theorem mixed_positive [Nonempty X] [IsProjective π] [Smooth π] (hp : Numerical.Pure π (d+1))
    (ha : A.IsVeryAmple π) (hm : More A H r) :
    ∃ m n : ℤ, r*n < m ∧ Leading (d+1) (fun t : ℤ ↦ hd π (A ^ t)) m ∧
      Leading d (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / H)) n := by
  obtain ⟨m,n,hl,h₁,h₂⟩ := onSmooth d X π hp A H ha r hm
  refine ⟨m,n,hl,Leading.succ.mpr (h₁.congr (.of_forall fun t ↦ ?_)),h₂⟩
  rw [zpow_sub,zpow_one,← div_eq_mul_inv]

#print axioms mixed_positive
end Positive.Active.Deng.Higher52
end
