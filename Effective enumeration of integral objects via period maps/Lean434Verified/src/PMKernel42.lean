import GenusRealBridge40
import GenusDetMetric40
import DengStratumHigher
import DengGramExtra
import DengSatKernel
import DengRankSurface

/-! # Terminal Plücker weights for the graph tensor

The actual descended arrow is used, not an arbitrary window of a VHS.  The
metric and its exceptional set below are constructed without any curvature
or weak positivity assumption. The upgrade to positivity is stated separately.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 6144
namespace Positive.Active.Deng.SatSingular.GraphKernel
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler
open GramImage GramImage.OpenRank GramBound

variable {Z : SchFT ℂ} {D : Set Z.X} {r : ℕ}
  {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} {H : Off D → Type}
  [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  (J : Readout B H) (K : ∀ p : Off D, B p.val → Prop)

open scoped Classical in
/-- Gram matrix of analytic germs in the actual metric, restricted off the edge. -/
def gram (s : Fin r → B.Raw) (z : Z.ratPt) : Matrix (Fin r) (Fin r) ℂ :=
  if hz : z.val.support ∉ D then Matrix.gram ℂ (fun a ↦ J ⟨z,hz⟩ (s a z)) else 0

/-- No Schwarz or curvature inequality here: the formula retains the
regular analytic sections, their kernel condition and independence. -/
def LocalFormula (r : ℕ) (L : Z.X.Line) (ψ : Z.ratPt → ℝ) (p : Off D) : Prop :=
  ∃ (s : Fin r → B.Raw) (t : Z.ratPt → ℂ),
    (∀ a, B.RegAt p.val (s a)) ∧ (∀ q : Off D, ∀ a, K q (s a q.val)) ∧
    LinearIndependent ℂ (fun a ↦ J p (s a p.val)) ∧
    (frames (Z.holLine cxPt L)).frame t p.val ∧
    ∀ᶠ z in 𝓝 p.val, ψ z - lns (t z) = Real.log ‖(gram J s z).det‖

/-- One weight for all auxiliary divisors; neither blow-ups nor choices of
local minors enter its definition. -/
structure Data (r : ℕ) (L : Z.X.Line) (bad : Set Z.X) (ψ : Z.ratPt → ℝ) : Prop where
  closed : IsClosed bad
  codim : ∀ x ∈ bad, 1 < Order.coheight x
  formula : ∀ p : Off D, p.val.val.support ∉ bad → LocalFormula J K r L ψ p
  slow : ∀ F : Set Z.X, IsClosed F → (boundaryIdeal F).IsCartier → D ∪ bad ⊆ F →
    SlowAtEdge F L ψ

section Algebraic
variable [IsIntegral Z.X] [Smooth Z.π] [∀ p, FiniteDimensional ℂ (H p)]
  {E N : ModSh.{0,0,0} Z.X.𝒪} (j : E.Hom N)
  (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (S : N.Sub)
  (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
local notation "g₁" => plucker Z.π hE hr hN j
local notation "ψ₁" => weight u J (g₁)
local notation "bad₁" => rankBad u J S r

private theorem density_off_bad (hj : j.range = S) (p : Off D) (hp : p.val.val.support ∉ bad₁) :
    0 < density u J (g₁) p 1 := by
  obtain ⟨v,_,hi⟩ := regular_columns j u J S hj p (r := r)
    (le_of_not_gt fun h ↦ hp (subset_closure ⟨p,h,rfl⟩))
  exact density_pos_of_independent j u J hE hr hN p hi

/-- A nonzero maximal minor at the centre trivializes the bidual determinant.
Only the complement of the closed rank-drop locus is used in this calculation. -/
theorem local_formula (hd : IsClosed D) (hj : j.range = S)
    (hk : ∀ p : Off D, ∀ w : E p.val.val.support, K p (u p.val (j p.val.val.support w)))
    (p : Off D) (hp : p.val.val.support ∉ bad₁) :
    LocalFormula J K r (detLine Z.π hE hr)⁻¹ (ψ₁) p := by
  obtain ⟨v,hv,hi⟩ := regular_columns j u J S hj p (r := r)
    (le_of_not_gt fun h ↦ hp (subset_closure ⟨p,h,rfl⟩))
  let s : Fin r → B.Raw := fun a z ↦ u z (j z.val.support (v a z.val.support))
  have hs (a) : B.RegAt p.val (s a) :=
    u.regAt (x := p.val) (s := j.rawMap (v a)) (j.regAt (hv a))
  let w := GramBound.volume hE hr v
  have hw : (detLine Z.π hE hr).RegAt p.val.val.support w := volume_reg hE hr hv
  have he (q : Off D) : density u J (g₁) q (w q.val.val.support) = ‖(gram J s q.val).det‖ := by
    rw [gram,dite_eq_left q.property]
    exact density_wedge j u J hE hr hN q (fun a ↦ v a q.val.val.support)
  have hd' : 0 < ‖(gram J s p.val).det‖ := by
    rw [gram,dite_eq_left p.property]
    exact norm_pos_iff.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi)
  rw [← he, density_scale] at hd'
  have hu : IsUnit (w p.val.val.support) := by
    apply (p.val.val.eval_ne_zero_iff w).mp
    intro h
    apply left_ne_zero_of_mul hd'.ne'
    change ‖p.val.val.eval w‖ ^ 2 = 0
    rw [h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  let t := LineBundle.unitize w
  have ht : (detLine Z.π hE hr).RegAt p.val.val.support t.val := hw.unitize hu
  refine ⟨s,_,hs,fun q a ↦ hk q _,hi,inverse_frame (y := p.val) ht,?_⟩
  have eq : ∀ᶠ z in 𝓝 p.val.val.support, t.val z = w z :=
    (LineBundle.toMod_regAt.mpr ht).eventuallyEq (LineBundle.toMod_regAt.mpr hw)
      (LineBundle.unitize_apply hu)
  have hsup : Continuous (fun z : Z.ratPt ↦ z.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  have ho : IsOpen {z : Z.ratPt | z.val.support ∉ D ∪ bad₁} :=
    (hd.union isClosed_closure).isOpen_compl.preimage hsup
  have hmem : p.val.val.support ∉ D ∪ bad₁ := fun h ↦ hp (h.resolve_left p.property)
  filter_upwards [ho.mem_nhds hmem, hsup.continuousAt.tendsto.eventually eq] with z hz hz'
  let q : Off D := ⟨z,fun h ↦ hz (Or.inl h)⟩
  have h : density u J (g₁) q (t.val z.val.support) = ‖(gram J s z).det‖ := by
    change t.val z.val.support = w z.val.support at hz'
    rw [hz']
    exact he q
  have hq := density_off_bad J j u S hE hr hN hj q (fun h ↦ hz (Or.inr h))
  have hn := (t.isUnit.map z.val.eval).ne_zero
  have e : (ψ₁) z = Real.log (density u J (g₁) q 1) := weight_off u J (g₁) q
  rw [e,← h,density_scale u J (g₁) q (t.val z.val.support),lns,norm_inv,inv_pow,
    Real.log_inv,sub_neg_eq_add]
  change Real.log _ + Real.log (‖z.val.eval t.val‖ ^ 2) =
    Real.log (‖z.val.eval t.val‖ ^ 2 * density u J (g₁) q 1)
  rw [Real.log_mul (pow_pos (norm_pos_iff.mpr hn) 2).ne' hq.ne',add_comm]

/-- Growth follows from regularity of the ambient Plücker map, not from a
bound on an inverse minor or a locally free extension of the kernel. -/
theorem data_of_saturation (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hj : j.range = S) (hcod : ∀ x ∈ bad₁, 1 < Order.coheight x)
    (hk : ∀ p : Off D, ∀ w : E p.val.val.support, K p (u p.val (j p.val.val.support w)))
    (hb : ∀ y : Z.ratPt, ∀ a : Equation D y, ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖)) :
    Data J K r (detLine Z.π hE hr)⁻¹ (bad₁) (ψ₁) := by
  refine ⟨isClosed_closure,hcod,local_formula J K j u S hE hr hN hd hj hk,?_⟩
  intro F hf hfc hi
  exact slowAtEdge_extra u J (g₁) (fun _ h ↦ hi (Or.inl h)) hd hc hf hfc hb
    (fun p hp ↦ density_off_bad J j u S hE hr hN hj p (fun h ↦ hp (hi (Or.inr h))))
end Algebraic

section Upgrade
open Q478.Twelve.PolarizedDifferential Q478.Twelve.CentralPolarization
open private smooth_log smooth_sq from DengSatSingular
open private subset_either from DengStratumHigher
open TopologicalSpace
variable {J K} {L : Z.X.Line} {ψ : Z.ratPt → ℝ} {bad : Set Z.X}

/-- Intrinsic local curvature test. Only nondegenerate tuples of regular
sections killed by the given operators are tested. -/
def KernelTest (J : Readout B H) (K : ∀ p : Off D, B p.val → Prop) (r : ℕ) (p : Off D) : Prop :=
  ∀ s : Fin r → B.Raw, (∀ a, B.RegAt p.val (s a)) → (∀ q : Off D, ∀ a, K q (s a q.val)) →
    LinearIndependent ℂ (fun a ↦ J p (s a p.val)) →
    SmoothAt (fun z ↦ Real.log ‖(gram J s z).det‖) p.val ∧
    ∀ γ : ℂ → Z.ratPt, HolAt γ 0 → γ 0 = p.val →
      Contact (fun t ↦ Real.log ‖(gram J s (γ t)).det‖)

/-- A single comparison for regular germs, independent of the rank and of
all choices of algebraic subobjects. Only the lowering at the centre is used. -/
def PolarComparison {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (M : Model V) (J : Readout B H)
    (K : ∀ p : Off D, B p.val → Prop) (p : Off D) : Prop :=
  ∃ (n : ℕ) (q : Z.ratPt → Cn n) (F : Cn n → Flag M) (k : ℤ) (u : B.Raw → Cn n → V),
    HolAt q p.val ∧ Horizontal (fun w ↦ (F w).fil) (q p.val) ∧
    (∀ s, B.RegAt p.val s → IsSection (fun w ↦ (F w).fil) (q p.val) k (u s)) ∧
    (∀ s, B.RegAt p.val s → K p (s p.val) → ∀ v,
      lowering F (q p.val) v ((F (q p.val)).Q k (u s (q p.val))) = 0) ∧
    ∀ s t, B.RegAt p.val s → B.RegAt p.val t → ∀ᶠ z in 𝓝 p.val,
      ∀ hz : z.val.support ∉ D,
      inner ℂ (J ⟨z,hz⟩ (s z)) (J ⟨z,hz⟩ (t z)) =
        (sg k : ℂ) * M.h ((F (q z)).Q k (u s (q z))) ((F (q z)).Q k (u t (q z)))

/-- Polarized curvature supplies both regularity and the disc inequality.
No metric on the determinant, choice of minor, or determinant bound is input. -/
theorem PolarComparison.test {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {p : Off D} (h : PolarComparison M J K p)
    (hd : IsClosed D) : KernelTest J K r p := by
  obtain ⟨n,q,F,k,u,hq,hF,hu,hk,he⟩ := h
  intro s hs ha hi
  let v := fun i ↦ u (s i)
  have he' : ∀ᶠ z in 𝓝 p.val, gram J s z = cols F k v (q z) := by
    have hsup : Continuous (fun z : Z.ratPt ↦ z.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    have a := (hd.isOpen_compl.preimage hsup).mem_nhds (x := p.val) p.property
    filter_upwards [a, eventually_all.mpr (fun i ↦ eventually_all.mpr
      (fun j ↦ he (s i) (s j) (hs i) (hs j)))] with z hz hz'
    change z.val.support ∉ D at hz
    rw [gram,dite_eq_left hz]
    ext i j
    exact hz' i j hz
  have hn : (cols F k v (q p.val)).det ≠ 0 := by
    rw [← he'.self_of_nhds,gram,dite_eq_left p.property]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi
  have eq : (fun z ↦ Real.log ‖(cols F k v (q z)).det‖) =ᶠ[𝓝 p.val]
      (fun z ↦ Real.log ‖(gram J s z).det‖) := he'.mono fun z hz ↦ by dsimp only; rw [hz]
  have hv (i) : IsSection (fun w ↦ (F w).fil) (q p.val) k (v i) := hu _ (hs i)
  refine ⟨((smooth_cols hF hv hn).comp hq.smoothAt).congr eq, ?_⟩
  intro γ hγ h₀
  have hg : HolAt q (γ 0) := h₀.symm ▸ hq
  have hh := contact_cols hF hv hn (fun w i ↦ hk _ (hs i) (ha p i) w)
    (hg.comp hγ).analyticAt (congrArg q h₀)
  exact hh.congr (eq.comp_tendsto (show Tendsto γ (𝓝 0) (𝓝 p.val) by
    rw [← h₀]; exact hγ.continuousAt.tendsto))

/-- Transport the result to every holomorphic frame of the actual inverse
line by a holomorphic unit; no differential condition on the frame is added. -/
theorem LocalFormula.good {p : Off D} (h : LocalFormula J K r L ψ p) (ht : KernelTest J K r p) :
    Good (frames (Z.holLine cxPt L)) ψ p.val := by
  obtain ⟨s,g,hs,hk,hi,hg,he⟩ := h
  obtain ⟨hm,hc⟩ := ht s hs hk hi
  let A := frames (Z.holLine cxPt L)
  intro f hf
  have hr := A.ratio hg hf
  have hn : (g/f) p.val ≠ 0 := div_ne_zero (A.ne_zero hg) (A.ne_zero hf)
  have eq : (fun z ↦ Real.log ‖(gram J s z).det‖ + lns ((g/f) z)) =ᶠ[𝓝 p.val]
      fun z ↦ ψ z - lns (f z) := by
    filter_upwards [he,A.persist hg,A.persist hf] with z h₁ h₂ h₃
    have hl := lns_mul (div_ne_zero (A.ne_zero h₂) (A.ne_zero h₃)) (A.ne_zero h₃)
    rw [div_mul_cancel₀ _ (A.ne_zero h₃)] at hl
    simp only [Pi.div_apply,← h₁,hl]; ring
  refine ⟨(hm.add (smooth_log (smooth_sq hr.smoothAt) (pow_pos (norm_pos_iff.mpr hn) 2).ne')).congr eq,?_⟩
  intro γ hγ h₀
  have hr' : HolAt (g / f) (γ 0) := h₀.symm ▸ hr
  have hn' : (g/f) (γ 0) ≠ 0 := h₀.symm ▸ hn
  have hu := Contact.lns_of_unit (hr'.comp hγ).analyticAt hn'
  exact ((hc γ hγ h₀).add hu).congr (eq.comp_tendsto (show Tendsto γ (𝓝 0) (𝓝 p.val) by rw [← h₀]; exact hγ.continuousAt.tendsto))

variable [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]

/-- Choose the Cartier set *after* specifying a scheme point. -/
theorem Data.moving (h : Data J K r L bad ψ) (hd : IsClosed D)
    (ht : ∀ p : Off D, p.val.val.support ∉ bad → KernelTest J K r p)
    {z : Z.X} (hz : z ∉ D ∪ bad) :
    ∃ F : Set Z.X, IsClosed F ∧ (boundaryIdeal F).IsCartier ∧ D ∪ bad ⊆ F ∧ z ∉ F ∧
      (∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt L)) ψ y) ∧
      SlowAtEdge F L ψ := by
  obtain ⟨F,hf,hfc,hi,_,hz'⟩ := ExceptionalDivisor.exists_boundary_at (Y := Z)
    (D := D ∪ bad) (hd.union h.closed).isOpen_compl Set.Subset.rfl (x := z) hz
  refine ⟨F,hf,hfc,hi,hz',?_,h.slow F hf hfc hi⟩
  intro y hy
  let p : Off D := ⟨y, fun e ↦ hy (hi (Or.inl e))⟩
  have hp : p.val.val.support ∉ bad := fun e ↦ hy (hi (Or.inr e))
  exact (h.formula p hp).good (ht p hp)

omit [Smooth Z.π] [IsProjective Z.π] in
theorem Data.generic (h : Data J K r L bad ψ) (hd : IsClosed D) (hne : Dᶜ.Nonempty) :
    genericPoint Z.X ∉ D ∪ bad := by
  obtain ⟨x,hx⟩ := hne
  have co : Order.coheight (genericPoint Z.X) = 0 := Order.coheight_eq_zero.mpr
    (fun _ _ ↦ Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
  rintro (hd'|hb)
  · exact hx (((genericPoint_spec Z.X).mem_closed_set_iff hd).mp hd' (Set.mem_univ x))
  · have hh := h.codim _ hb
    rw [co] at hh
    exact (not_lt_of_ge zero_le_one) hh

/-- No tests on an auxiliary Cartier set. Only positive-dimensional
irreducible subvarieties of the original edge and codimension-two drop locus
can remain. Use the identity map to descend from the reduced whole space. -/
theorem Data.approximable (h : Data J K r L bad ψ) (hd : IsClosed D) (hne : Dᶜ.Nonempty)
    (ht : ∀ p : Off D, p.val.val.support ∉ bad → KernelTest J K r p)
    (hb : ∀ T : Set Z.X, IsClosed T → IsIrreducible T → T ⊆ D → T.Infinite →
      Approximable ((boundaryIdeal T).subschemeι.lineMap L))
    (hr : ∀ T : Set Z.X, IsClosed T → IsIrreducible T → ¬ T ⊆ D → T ⊆ bad →
      (∀ x ∈ T, 1 < Order.coheight x) → T.Infinite →
      Approximable ((boundaryIdeal T).subschemeι.lineMap L)) : Approximable L := by
  have hw : Approximable ((boundaryIdeal (Set.range (𝟙 Z.X))).subschemeι.lineMap L) := by
    have hu : Set.range (𝟙 Z.X) = Set.univ := Set.eq_univ_of_forall fun x ↦ ⟨x,rfl⟩
    rw [hu]
    refine approximable_stratum_of_moving (Z := Z) (D := D ∪ bad) isClosed_univ
      (IrreducibleSpace.isIrreducible_univ _) (fun he ↦ h.generic hd hne (he (Set.mem_univ _))) ?_ ?_
    · intro z _ hz
      obtain ⟨F,hf,_,_,hz',hg,hs⟩ := h.moving hd ht hz
      exact ⟨F,ψ,hf,hz',hg,hs⟩
    · intro T hc hi _ hsub hinf
      by_cases htd : T ⊆ D
      · exact hb T hc hi htd hinf
      have htb := (subset_either hc hi hd h.closed hsub).resolve_left htd
      exact hr T hc hi htd htb (fun x hx ↦ h.codim x (htb hx)) hinf
  have ha := approximable_of_reduced_image (Z := Z) (𝟙 Z.X) hw
  rwa [Scheme.Hom.id_lineMap,MonoidHom.id_apply] at ha

theorem Data.surface (h : Data J K r L bad ψ) (hd : IsClosed D) (hne : Dᶜ.Nonempty)
    (dim : topologicalKrullDim Z.X ≤ 2)
    (ht : ∀ p : Off D, p.val.val.support ∉ bad → KernelTest J K r p)
    (hb : ∀ T : Set Z.X, IsClosed T → IsIrreducible T → T ⊆ D → T.Infinite →
      Approximable ((boundaryIdeal T).subschemeι.lineMap L)) : Approximable L := by
  have hf := finite_of_codim_two_surface (Z := Z) dim h.closed h.codim
  exact h.approximable hd hne ht hb (fun _ _ _ _ hsub _ hinf ↦ (hinf (hf.subset hsub)).elim)
end Upgrade
end Positive.Active.Deng.SatSingular.GraphKernel

namespace Positive.Active.Deng.SatSingular.GraphKernel
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler
open GramImage GramImage.OpenRank GramBound
variable {Z : SchFT ℂ} {D : Set Z.X} {r : ℕ}
  {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} {H : Off D → Type}
  [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  [IsIntegral Z.X] [Smooth Z.π] [∀ p, FiniteDimensional ℂ (H p)]
  {E N P : ModSh.{0,0,0} Z.X.𝒪} (θ : N.Hom P) (f : E.Hom θ.ker.mod)
  (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H) (K : ∀ p : Off D, B p.val → Prop)
set_option maxHeartbeats 500000
/-- The input map lands in the kernel; take its saturation there but its
rank on the ambient ordinary fibres. -/
theorem of_kernel (hu : u.IsBC) (hd : ∀ p : Off D, Detects (J p))
    (hf : Injective (f (genericPoint Z.X))) (hr : genericRank E = r)
    (hN : N.VB) (hS : (saturation f).mod.FT) (hsr : genericRank (saturation f).mod = r)
    (ha : (θ.ker.subtype.comp (saturation f).subtype).range = saturation (θ.ker.subtype.comp f))
    (hc : IsClosed D) (hcart : (boundaryIdeal D).IsCartier)
    (hk : ∀ p : Off D, ∀ w : N p.val.val.support, θ p.val.val.support w = 0 → K p (u p.val w))
    (hb : ∀ y : Z.ratPt, ∀ a : Equation D y, ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖)) :
    ∃ ψ, Data J K r (detLine Z.π hS hsr)⁻¹ (rankBad u J (saturation (θ.ker.subtype.comp f)) r) ψ := by
  have hR := (saturation_rank (θ.ker.subtype.comp f) ((θ.ker.subtype_injective _).comp hf)).trans hr
  have hx := saturated_rankBad_codim u J hu hd (θ.ker.subtype.comp f) hN hR
  refine ⟨_,data_of_saturation J K (θ.ker.subtype.comp (saturation f).subtype) u _ hS hsr hN
    hc hcart ha hx ?_ hb⟩
  intro p w
  exact hk p _ ((saturation f).subtype p.val.val.support w).property
end Positive.Active.Deng.SatSingular.GraphKernel

namespace Positive.Active.Deng.BlockRead
variable {Y : SchFT ℂ} {N E M' : ModSh.{0,0,0} Y.X.𝒪} {l k : ℕ}
  {B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps B M'}
  {θ : E.Hom (N.tensor M')} (Q : Matched B d k θ)
theorem Matched.outgoing_zero (x : Y.ratPt) (w : E x.val.support) (hw : θ x.val.support w = 0) :
    outgoing B d Q.index x (Q.u x w) = 0 := by
  rw [Q.comm,hw,map_zero]
end Positive.Active.Deng.BlockRead

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Saturated
open Deng.SatSingular GramTransition GramImage OpenRank
open ImmersedPolarized Q478.Twelve.PolarizedDifferential Deng.FilteredReadings.Coframe
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "H₀" => r.readingHiggs h T.B n
set_option quotPrecheck false in
local notation "𝒜" => fun j : Fin (m+2) ↦ (ℛ j.val).toMod
set_option quotPrecheck false in
local notation "δ" => fun j : Fin (m+1) ↦ ((adjacent_log_actions (r := r) (h := h)
    (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue
open Deng.SatSingular.GraphKernel
local notation "φ" => T.B.Z.π.anHolMap cxPt

/-- The pointwise test is on the actual tensor Higgs operator, in every
ordinary tangent direction, not just in the direction of a chosen disc. -/
def graphKilled (d : ℕ) (p : Off Δ) (v : (ℛ d).toMod p.val) : Prop :=
  ∀ a : Tg p.val, (H₀) (⟨p,trivial⟩ : 𝓟) a ((ℛ d).offValue ⟨p,trivial⟩ v) = 0

end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
