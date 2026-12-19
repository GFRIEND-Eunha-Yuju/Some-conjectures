import PMOpen42
import PathAlgebraic

/-!
# §6.1. Exact test for applying finite Riemann existence to the unreduced germ cover

This tests the actual analytic space used in `global_sections`, not a finite quotient of it.
The distinction between finite fibres of a map to an orbit space and finite orbits matters.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.Active Positive.PathGeneration
open Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.NodeCharts
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {obs : π.An s₀ → Set (D.Domain b)}
    (H : ∀ x, Representative D b Γ hΓ obs x)

/-- Evaluation of the *actual* germ fibre gives the entire observed flag orbit. -/
theorem fibre_values (x : π.An s₀) :
    (fun p : Point (patch H) (branch H) ↦ p.germ.value) '' (Point.base ⁻¹' {x}) =
      Subtype.val '' obs x := by
  let := D.flagAction b Γ hΓ
  ext F
  constructor
  · rintro ⟨⟨z,w,i,g,hi,hw⟩,hz,rfl⟩
    change z = x at hz
    subst z w
    rw [← orbit H i g x hi]
    exact MulAction.mem_orbit_self _
  · intro hF
    rw [← orbit H x 1 x (mem H x)] at hF
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hF
    refine ⟨sectionAt (patch H) (branch H) x g ⟨x,mem H x⟩,rfl,?_⟩
    change branch H x g x = F
    simpa only [branch,one_smul] using hg

/-- The chart centred at `x` represents every sheet there. -/
private theorem through [Smooth π] [Countable Γ] (x : π.An s₀)
    (p : Point (patch H) (branch H)) (h : p.base = x) :
    ∃ g, sectionAt (patch H) (branch H) x g ⟨x,mem H x⟩ = p := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  let := smooth_lpc π s₀
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  obtain ⟨i,a,hi,he⟩ := p.represented
  subst x
  obtain ⟨O,⟨ho,hyo,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis p.base).mem_iff.mp
    (((op H i).inter (op H p.base)).mem_nhds ⟨hi,mem H _⟩)
  obtain ⟨g,eg⟩ := Prescribed.overlap (F := branch H i a) (G := fun z ↦ ((H p.base).F z).val)
    hm ho hc (fun z hz ↦ horizontal H i a z (hs hz).1)
    (fun z hz ↦ (H p.base).hor z (sub H p.base (hs hz).2)) (by
      intro z hz
      rw [orbit H i a z (hs hz).1,← Pure.forget_orbit D b Γ hΓ,
        (H p.base).proj z (sub H p.base (hs hz).2)])
  refine ⟨g,?_⟩
  apply sheet_inj p.base g
  · exact ⟨mem H _,rfl⟩
  · refine ⟨mem H _,he.trans (Germ.coe_eq.mpr ?_)⟩
    exact (ho.eventually_mem hyo).mono fun _ hw ↦ eg hw
  · rfl

/-- Simultaneously distinguish all distinct translates by evaluation at one point of the
connected chart. Only a countable union of proper coincidence loci is discarded. -/
theorem separating_point [Smooth π] [Countable Γ] (x : π.An s₀) :
    ∃ y ∈ patch H x, ∀ g k, branch H x g y = branch H x k y →
      EqOn (branch H x g) (branch H x k) (patch H x) := by
  classical
  let U := patch H x
  have ho : IsOpen U := op H x
  obtain ⟨n,c,hc,_⟩ := horizontal H x 1 x (mem H x)
  have hu : U ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hc]; exact ho.mem_nhds (mem H x)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (c.open_target.mem_nhds (c.map_source hc))
    ((c.symm_regAt (c.map_source hc)).continuousAt.preimage_mem_nhds hu))
  let T := Metric.ball (c x) r
  let d (z : T) := c.symm z.val
  have md (z : T) : d z ∈ U := (sub z.property).2
  have cd : Continuous d := c.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun z ↦ (sub z.property).1)
  have : Nonempty T := ⟨⟨_,Metric.mem_ball_self hr⟩⟩
  have : BaireSpace T := Metric.isOpen_ball.baireSpace
  let f (g : Γ) := branch H x g
  have cf (g : Γ) : Continuous (fun y : T ↦ f g (d y)) :=
    (horizontal H x g).continuousOn.comp_continuous cd md
  let P := {p : Γ × Γ // ¬ EqOn (f p.1) (f p.2) U}
  let G (p : P) := {y : T | f p.val.1 (d y) ≠ f p.val.2 (d y)}
  have og (p : P) : IsOpen (G p) := isOpen_ne_fun (cf _) (cf _)
  have dg (p : P) : Dense (G p) := by
    apply dense_iff_inter_open.mpr
    rintro O hO ⟨z,hz⟩
    by_contra h
    apply p.property
    apply horizontal_eqOn ho isPreconnected_connectedComponentIn
      (horizontal H x _) (horizontal H x _) (md z)
    have hzt := (sub z.property).1
    have ht : Tendsto c (𝓝 (d z)) (𝓝 z.val) := by
      simpa only [d,c.right_inv hzt] using (c.regAt (c.map_target hzt)).continuousAt.tendsto
    have hn := Metric.isOpen_ball.isOpenMap_subtype_val.image_mem_nhds (hO.mem_nhds hz)
    filter_upwards [ht hn,c.eventually_left_inv (c.map_target hzt)] with t hm he
    obtain ⟨w,hw,hwc⟩ := hm
    rw [← show d w = t from (congrArg c.symm hwc).trans he]
    exact by_contra fun hw' ↦ h ⟨w,hw,hw'⟩
  obtain ⟨y,hy⟩ := (dense_iInter_of_isOpen og dg).nonempty
  refine ⟨d y,md y,fun g k eq ↦ ?_⟩
  by_contra he
  exact (mem_iInter.mp hy ⟨(g,k),he⟩) eq

/-- The raw cover is finite exactly for finite *orbits*, not finite preimages of orbits. -/
theorem finite_cover_iff [Smooth π] [Countable Γ] :
    FinCovering (Point.base : Point (patch H) (branch H) → π.An s₀) ↔
      ∀ x, (obs x).Finite := by
  constructor
  · intro hf x
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    rw [← fibre_values H x]
    exact (hf.finite_fiber x).image _
  · intro hf
    refine ⟨covering H,fun x ↦ ?_⟩
    obtain ⟨y,hy,sep⟩ := separating_point H x
    let F := (Point.base : Point (patch H) (branch H) → π.An s₀) ⁻¹' {x}
    choose g hg using fun p : F ↦ through H x p.val p.property
    let v (p : F) := branch H x (g p) y
    have inj : Function.Injective v := by
      intro p q h
      have e := sep _ _ h
      apply Subtype.ext
      rw [← hg p,← hg q]
      apply sheet_inj x (g q)
      · exact ⟨mem H x,Germ.coe_eq.mpr (((op H x).eventually_mem (mem H x)).mono fun _ hx ↦ e hx)⟩
      · exact ⟨mem H x,rfl⟩
      · rfl
    apply finite_coe_iff.mp
    apply (finite_range_iff inj).mp
    refine ((hf y).image Subtype.val).subset ?_
    rintro _ ⟨p,rfl⟩
    rw [← orbit H x (g p) y hy]
    let := D.flagAction b Γ hΓ
    exact MulAction.mem_orbit_self _

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} {period : J.obj.ratPt → Set (D.Domain b)}

/-- Riemann existence for exactly the cover appearing in `Arrows.global_sections`, on the
whole modification, iff each observed orbit on the original node is finite. This is not a
criterion for a finite *quotient* of a frame system. -/
theorem raw_ret_iff [Countable Γ]
    (L : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x) :
    (∃ (Z : SchFT ℂ) (e : Z.X ⟶ A.N.Y) (w : e ≫ A.N.π = Z.π)
        (u : Point (patch L) (branch L) ≃ₜ Z.ratPt),
        IsFinite e ∧ Etale e ∧ Surjective e ∧ ∀ z, e.an w (u z) = z.base) ↔
      ∀ x : I.obj.ratPt, (period (f.pt x)).Finite := by
  have := IsQuasiProjective.isSeparated A.N.π
  have := IsQuasiProjective.locallyOfFiniteType A.N.π
  have : QuasiCompact A.N.π := IsQuasiProjective.quasiCompact
  have : IsSFT A.N.π := {}
  let Y : SchFT ℂ := ⟨A.N.Y,A.N.π⟩
  have : Smooth Y.π := inferInstanceAs (Smooth A.N.π)
  constructor
  · rintro ⟨Z,e,w,u,hf,_,_,hu⟩ x
    let r : Z ⟶ Y := ⟨e,w⟩
    have : IsFinite r.hom := hf
    obtain ⟨_,_,_,sq,_,_⟩ := analytic_resolution A.resolves s₀ A.dense
    obtain ⟨y,rfl⟩ := sq x
    apply (finite_cover_iff L).mp _ y
    refine ⟨covering L,fun z ↦ ?_⟩
    have fin : (r.pt ⁻¹' {z}).Finite := Set.finite_coe_iff.mp (r.finite_pointsFiber z)
    apply (fin.preimage u.injective.injOn).subset
    intro a ha
    exact (hu a).trans ha
  · intro ho
    have h := (finite_cover_iff L).mpr (fun y ↦ ho (A.q.an A.resolves.over y))
    obtain ⟨Z,e,u,hf,he,hu⟩ := LocalSystem.smooth_finite_covering (O := Y) _ h
    refine ⟨Z,e.hom,e.over,u,hf,he,?_,hu⟩
    apply resolve_surjective e (s := s₀)
    intro y
    obtain ⟨a,ha⟩ := onto L y
    exact ⟨u a,(hu a).trans ha⟩

end Positive.TheoremSix.Isolated.NodeCharts
end
