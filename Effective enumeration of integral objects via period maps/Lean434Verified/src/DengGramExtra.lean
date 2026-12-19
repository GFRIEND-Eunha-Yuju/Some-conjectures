import DengGramMarked
import DengExtraBoundary

/-! # Extending the growth estimate across a rank-drop locus

The regular Plücker section is defined on the ambient space, even over the
vanishing locus of all maximal minors.  Compare its growth with an equation
of a larger Cartier set `F`.  The logarithm is taken only off `F`.  There is
no assertion of a positive density at an exceptional point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped ComplexConjugate
namespace Positive.Active.Deng.SatSingular.GramBound
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false

variable {Z : SchFT ℂ} {D : Set Z.X} {y : Z.ratPt} {r : ℕ}
    {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]

variable {F : Set Z.X}

/-- The approach filter for `F` maps into the approach filter for `D`;
the two filters need not be equal. -/
theorem restrict_density_slow (i : D ⊆ F) (hf : IsClosed F) (a : Equation D y)
    (b : Equation F y) (v : Off D → ℝ)
    (hv : Slow (punct D y) (fun z ↦ a.radius z.val) v) :
    Slow (punct F y) (fun z ↦ b.radius z.val)
      (fun z ↦ v ⟨z.val,fun h ↦ z.property (i h)⟩) := by
  let f : Off F → Off D := fun z ↦ ⟨z.val,fun h ↦ z.property (i h)⟩
  have ht : Tendsto f (punct F y) (punct D y) :=
    tendsto_comap_iff.mpr ((punct_val F y).mono_right
      (nhdsWithin_mono _ (fun _ hp hd ↦ hp (i hd))))
  obtain ⟨C,hC,hb⟩ := a.extra_bound b i
  refine hv.pullback_dvd ht hC (N := 1) one_pos ((punct_val F y).eventually (b.pos hf)) ?_
  filter_upwards [(punct_nhds F y).eventually hb] with z hz
  rw [pow_one]
  exact hz

section Density
variable {N : ModSh.{0,0,0} Z.X.𝒪} {L : Z.X.Line}
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    (g : L.toMod.Hom (N.exterior r))


/-- No rank test at the points added to the divisor. In particular, this
uses the upper estimate on the regular exterior section, not on its inverse. -/
theorem slowAtEdge_extra (i : D ⊆ F) (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hf : IsClosed F) (hfc : (boundaryIdeal F).IsCartier)
    (hb : ∀ y : Z.ratPt, ∀ a : Equation D y, ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖))
    (hp : ∀ p : Off D, p.val.val.support ∉ F → 0 < density u J g p 1) :
    SlowAtEdge F L⁻¹ (weight u J g) := by
  intro y _
  obtain ⟨a⟩ := equation_exists hc y
  obtain ⟨b⟩ := equation_exists hfc y
  obtain ⟨s,hs⟩ := L.exists_frame' y.val.support
  refine ⟨_,b,inverse_frame (y := y) hs,?_⟩
  have hm : Set.range (fun p : Off F ↦ p.val) ∈ away F y := by
    filter_upwards [show ∀ᶠ z in away F y, z.val.support ∉ F from self_mem_nhdsWithin] with z hz
    exact ⟨⟨z,hz⟩,rfl⟩
  apply (Slow.comap_iff_of_mem hm _ _).mpr
  apply (restrict_density_slow i hf a b _ (density_slow u J g hd a (hb y a) hs)).mono
  filter_upwards with z
  let p : Off D := ⟨z.val,fun h ↦ z.property (i h)⟩
  have hn := (s.isUnit.map p.val.val.eval).ne_zero
  have he := pow_pos (norm_pos_iff.mpr (inv_ne_zero hn)) 2
  change Real.exp (weight u J g p.val - lns ((p.val.val.eval s.val)⁻¹)) ≤
    density u J g p (s.val p.val.val.support)
  rw [weight_off,Real.exp_sub,Real.exp_log (hp p z.property),lns,Real.exp_log he,
    density_scale u J g p (s.val p.val.val.support), norm_inv, inv_pow, div_inv_eq_mul,
    mul_comm]
  exact le_refl _
end Density

section Interior
variable {N : ModSh.{0,0,0} Z.X.𝒪} {L : Z.X.Line}
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    (g : L.toMod.Hom (N.exterior r))
    {G : Z.ratPt → Matrix (Fin r) (Fin r) ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {A T : ModSh.{0,0,0} X.𝒪}
    {θ : A.Hom T} {S : A.Sub} {x : X.pt ℂ}

/-- The frame calculation is local at an ordinary point of the smaller
open. No nonvanishing is used outside that open. -/
theorem gramAt_of_section_extra (i : D ⊆ F) (hf : IsClosed F)
    (hp : ∀ t : Off D, t.val.val.support ∉ F → 0 < density u J g t 1)
    (p : Off D) (hsupp : p.val.val.support ∉ F) {s : Z.X.Raw}
    (hs : L.RegAt p.val.val.support s)
    (he : ∀ t : Off D, density u J g t (s t.val.val.support) = ‖(G t.val).det‖)
    (hc : ColumnAt M θ S r x G p.val) :
    GramAt M θ S r x (frames (Z.holLine cxPt L⁻¹)) (weight u J g) p.val := by
  obtain ⟨hu,_⟩ := frame_of_columns u J g p s (he p) hc
  let t := LineBundle.unitize s
  have ht : L.RegAt p.val.val.support t.val := hs.unitize hu
  refine ⟨G,_,1,hc,inverse_frame (y := p.val) ht,one_pos,?_⟩
  have eq : ∀ᶠ z in 𝓝 p.val.val.support, t.val z = s z :=
    (LineBundle.toMod_regAt.mpr ht).eventuallyEq (LineBundle.toMod_regAt.mpr hs)
      (LineBundle.unitize_apply hu)
  have ho : IsOpen {z : Z.ratPt | z.val.support ∉ F} :=
    hf.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hsup : Continuous (fun z : Z.ratPt ↦ z.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  filter_upwards [ho.mem_nhds hsupp, hsup.continuousAt.tendsto.eventually eq] with z hz hz'
  let w : Off D := ⟨z,fun h ↦ hz (i h)⟩
  have h : density u J g w (t.val z.val.support) = ‖(G z).det‖ := by
    change t.val z.val.support = s z.val.support at hz'
    rw [hz']
    exact he w
  have hn := (t.isUnit.map z.val.eval).ne_zero
  have e : weight u J g z = Real.log (density u J g w 1) := weight_off u J g w
  rw [e,one_mul,← h,density_scale u J g w (t.val z.val.support),lns,norm_inv,inv_pow,
    Real.log_inv,sub_neg_eq_add]
  change Real.log _ + Real.log (‖z.val.eval t.val‖ ^ 2) =
    Real.log (‖z.val.eval t.val‖ ^ 2 * density u J g w 1)
  have hn' := (pow_pos (norm_pos_iff.mpr hn) 2).ne'
  rw [Real.log_mul hn' (hp w hz).ne',add_comm]
end Interior

#print axioms restrict_density_slow
#print axioms slowAtEdge_extra
#print axioms gramAt_of_section_extra
end Positive.Active.Deng.SatSingular.GramBound
end
