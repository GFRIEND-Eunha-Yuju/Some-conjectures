import GenusActiveRadius40
import GenusFreeCrossExtra40

/-! # Integer monomials on the full and the selected SNC complements

The exponents are signed integers, not complex powers on a chosen branch. A zero exponent
removes a factor identically, even on its zero locus. The statements on the selected open
set use its own punctured filter; those for the original words only use the full complement.
-/
noncomputable section
open Filter Topology Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option autoImplicit false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback

namespace Deng.AxisTwist
variable {n : ℕ} {X : Type*} (A : Finset (Fin n)) (g : Fin n → ℤ) (t : X → Cn n)

/-- Signed exponents on the normal axes only. In particular, `g` can be a different
integer vector for each word of a tensor basis. -/
def monomial (x : X) : ℂ := ∏ i ∈ A, t x i ^ g i

theorem norm_monomial (x : X) :
    ‖monomial A g t x‖ = ∏ i ∈ A, ‖t x i‖ ^ g i := by
  simp only [monomial, norm_prod, norm_zpow]

theorem monomial_neg : monomial A (-g) t = fun x ↦ (monomial A g t x)⁻¹ := by
  funext x
  simp only [monomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

/-- No condition at all on `t` along the omitted axes, not even at a zero. -/
theorem monomial_sdiff (O : Finset (Fin n)) (hg : ∀ i ∈ O, g i = 0) :
    monomial A g t = monomial (A \ O) g t := by
  funext x
  symm
  refine Finset.prod_subset Finset.sdiff_subset fun i hi hn ↦ ?_
  have ho : i ∈ O := by_contra fun h ↦ hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  rw [hg i ho, zpow_zero]

variable [TopologicalSpace X] [Plots X] {x : X}

private theorem holAt_zpow {f : X → ℂ} (hf : HolAt f x) (hn : f x ≠ 0) (m : ℤ) :
    HolAt (fun y ↦ f y ^ m) x := by
  cases m with
  | ofNat k =>
    change HolAt (fun y ↦ f y ^ (k : ℤ)) x
    simp only [zpow_natCast]
    exact hf.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (hf.pow (k + 1)).inv (pow_ne_zero _ hn)

/-- A holomorphic unit on the locus where all normal coordinates are nonzero. -/
theorem holAt_ne_zero (ht : HolAt t x) (hn : ∀ i ∈ A, t x i ≠ 0) :
    HolAt (monomial A g t) x ∧ monomial A g t x ≠ 0 := by
  constructor
  · exact RegAt.prod (f := fun i y ↦ t y i ^ g i)
      fun i hi ↦ holAt_zpow (ht.apply i) (hn i hi) (g i)
  · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hn i hi)

theorem holAt_ne_zero_snc {ρ : ℝ} (ht : HolAt t x) (hx : t x ∈ sncBox A ρ) :
    HolAt (monomial A g t) x ∧ monomial A g t x ≠ 0 :=
  holAt_ne_zero A g t ht fun i hi ↦ (hx i).2 hi

/-- The same full product on a larger open set, punctured only at the selected axes. -/
theorem holAt_ne_zero_sdiff (O : Finset (Fin n)) (hg : ∀ i ∈ O, g i = 0)
    (ht : HolAt t x) (hn : ∀ i ∈ A \ O, t x i ≠ 0) :
    HolAt (monomial A g t) x ∧ monomial A g t x ≠ 0 := by
  rw [monomial_sdiff A g t O hg]
  exact holAt_ne_zero _ _ _ ht hn

end Deng.AxisTwist

namespace Deng.FilteredReadings
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {ι E H : Type}
    [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {p : OffOn D U} {s : OffOn D U → E}
    {f : OffOn D U → ℂ}

/-- Scale the holomorphic lifts, not the possibly discontinuous storage chart. -/
theorem LiftAt.hol_smul (hs : C.LiftAt s p) (hf : HolAt f p) :
    C.LiftAt (fun q ↦ f q • s q) p := by
  intro i hi
  obtain ⟨v,hv,he⟩ := hs i hi
  refine ⟨fun q ↦ f q • v q, fun l ↦ ?_, ?_⟩
  · simp only [map_smul, smul_eq_mul]
    exact hf.mul (hv l)
  filter_upwards [he] with q hq h
  refine ⟨Submodule.smul_mem _ _ (hq h).1, ?_⟩
  rw [map_smul, map_smul, (hq h).2]

theorem liftAt_hol_smul_iff (hf : HolAt f p) (hn : f p ≠ 0) :
    C.LiftAt (fun q ↦ f q • s q) p ↔ C.LiftAt s p := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.hol_smul hf⟩
  apply (hs.hol_smul (hf.inv hn)).congr
  filter_upwards [hf.continuousAt.eventually_ne hn] with q hq
  exact inv_smul_smul₀ hq (s q)

/-- No finite-index or positive-rank hypothesis is needed for this diagonal change. -/
theorem liftAt_basis_hol_smul {κ : Type*} {v : κ → OffOn D U → E}
    (a : κ → OffOn D U → ℂ) (ha : ∀ j, HolAt (a j) p ∧ a j p ≠ 0)
    (hb : ∃ B : Basis κ ℂ (C.valueSpace p), ∀ j, (B j).val = v j p ∧ C.LiftAt (v j) p) :
    ∃ B : Basis κ ℂ (C.valueSpace p), ∀ j,
      (B j).val = a j p • v j p ∧ C.LiftAt (fun q ↦ a j q • v j q) p := by
  obtain ⟨B,hB⟩ := hb
  have hu : ∀ j, IsUnit (a j p) := fun j ↦ isUnit_iff_ne_zero.mpr (ha j).2
  refine ⟨B.isUnitSMul (w := fun j ↦ a j p) hu, fun j ↦
    ⟨?_, (hB j).2.hol_smul (ha j).1⟩⟩
  rw [Basis.isUnitSMul_apply, Submodule.coe_smul_of_tower, (hB j).1]

end Deng.FilteredReadings

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
open LocalFrames Deng.GradedFrame Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {Y U : SchFT ℂ} {j : P.O ⟶ Y} {π : U ⟶ P.O} {d₀ : ℕ}
    (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h D} {k : ℕ}
    {a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}
    {x : D.Z.ratPt} (I : r.GeneralChart h a D x)
local notation "Aᵢ" => normalAxes I.n I.C.dim
local notation "Nᵢ" => Fin (I.n + I.C.dim)

/-- Use the same formula on the active open set and its full-complement restriction. -/
def axisTwist (g : Nᵢ → ℤ) {δ : Set D.Z.X} {W : Set D.Z.ratPt} (p : OffOn δ W) : ℂ :=
  AxisTwist.monomial (Aᵢ) g I.t p.val.val

theorem norm_axisTwist (g : Nᵢ → ℤ) {δ : Set D.Z.X} {W : Set D.Z.ratPt} (p : OffOn δ W) :
    ‖I.axisTwist g p‖ = ∏ i ∈ (Aᵢ), ‖I.t p.val.val i‖ ^ g i :=
  AxisTwist.norm_monomial _ _ _ _

/-- At a point of the full complement, test holomorphicity in the ambient `OffOn`
space itself. This includes `δ = D.boundary.divisor`, not just the smaller open set. -/
theorem axisTwist_full (g : Nᵢ → ℤ) {δ : Set D.Z.X} {W : Set D.Z.ratPt} (p : OffOn δ W)
    (hp : p.val.val ∈ I.C.patch) (ho : p.val.val.val.support ∉ (Set.range D.w.hom)ᶜ) :
    HolAt (I.axisTwist g) p ∧ I.axisTwist g p ≠ 0 := by
  have ht : HolAt I.t p.val.val := (crossing_coord D I.ι I.C).2.1 hp
  have hu := AxisTwist.holAt_ne_zero_snc (Aᵢ) g I.t ht (I.at_off hp ho).1
  exact ⟨hu.1.comp (x := p) (f := fun q ↦ q.val.val) (hol_val_val p), hu.2⟩

theorem axisTwist_off (W : Set D.Z.ratPt) :
    ∀ᶠ p in punctOn (Set.range D.w.hom)ᶜ x W, ∀ g : Nᵢ → ℤ,
      HolAt (I.axisTwist g) p ∧ I.axisTwist g p ≠ 0 := by
  have hn := (punct_nhds _ x).comp (punctOn_val (Set.range D.w.hom)ᶜ x W)
  filter_upwards [hn.eventually (I.C.open_patch.eventually_mem I.C.mem_patch)] with p hp g
  exact I.axisTwist_full g p hp p.val.property

section Active
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
variable {Z : WindowCompletion P.O}
    {D' : SheetModel π Z.j (AtlasArc F.B F.C.covering F.C.laws Z.j) d₀}
    {x' : D'.Z.ratPt} (K : r.GeneralChart h a D' x')
local notation "Aₖ" => normalAxes K.n K.C.dim
local notation "Oₖ" => K.omittedAxes.toFinset
local notation "Nₖ" => Fin (K.n + K.C.dim)
local notation "Δₖ" => D'.boundary.divisor

/-- The reduced selected equation is positive off the selected divisor. Each selected
coordinate is therefore nonzero there, without puncturing any omitted axis. -/
theorem selected_axes_ne_zero (d : K.LogData) (W : Set D'.Z.ratPt) :
    ∀ᶠ p in punctOn Δₖ x' W, ∀ i ∈ (Aₖ) \ (Oₖ), K.t p.val.val i ≠ 0 := by
  obtain ⟨e,he⟩ := K.active_equation d
  have hn := (punct_nhds Δₖ x').comp (punctOn_val Δₖ x' W)
  have hp := (punctOn_val Δₖ x' W).eventually ((punct_val Δₖ x').eventually
    (e.pos D'.active_snc.isClosed))
  filter_upwards [hn.eventually he,hp] with p hprod hpos i hi
  have hne : (∏ j ∈ (Aₖ) \ (Oₖ), ‖K.t p.val.val j‖) ≠ 0 :=
    (hprod.symm.trans_ne hpos.ne')
  exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hne i hi)

/-- One active punctured neighbourhood works for all integer twists supported on the
selected axes. Membership in the full complement is not required. -/
theorem axisTwist_active (d : K.LogData) (W : Set D'.Z.ratPt) :
    ∀ᶠ p in punctOn Δₖ x' W, ∀ g : Nₖ → ℤ, (∀ i ∈ (Oₖ), g i = 0) →
      HolAt (K.axisTwist g) p ∧ K.axisTwist g p ≠ 0 := by
  have hn := (punct_nhds Δₖ x').comp (punctOn_val Δₖ x' W)
  filter_upwards [hn.eventually (K.C.open_patch.eventually_mem K.C.mem_patch),
    K.selected_axes_ne_zero d W] with p hp hne g hg
  have ht : HolAt K.t p.val.val := (crossing_coord D' K.ι K.C).2.1 hp
  have hu := AxisTwist.holAt_ne_zero_sdiff (Aₖ) g K.t (Oₖ) hg ht hne
  exact ⟨hu.1.comp (x := p) (f := fun q ↦ q.val.val) (hol_val_val p), hu.2⟩

/-- Preserve any liftable frame already given on the *active* open set, including its
fibres over the omitted axes. No restriction to the full complement is used. -/
theorem axisTwist_active_liftAt_basis (d : K.LogData) {W : Set D'.Z.ratPt}
    {κ ι E H' : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H']
    [NormedSpace ℂ H'] {C : FilteredReadings Δₖ W ι E H'} {v : κ → OffOn Δₖ W → E}
    (g : κ → Nₖ → ℤ) (hg : ∀ j, ∀ i ∈ (Oₖ), g j i = 0)
    (hb : ∀ᶠ p in punctOn Δₖ x' W, ∃ B : Basis κ ℂ (C.valueSpace p),
      ∀ j, (B j).val = v j p ∧ C.LiftAt (v j) p) :
    ∀ᶠ p in punctOn Δₖ x' W, ∃ B : Basis κ ℂ (C.valueSpace p), ∀ j,
      (B j).val = K.axisTwist (g j) p • v j p ∧
      C.LiftAt (fun q ↦ K.axisTwist (g j) q • v j q) p := by
  filter_upwards [K.axisTwist_active d W,hb] with p hp hbp
  exact FilteredReadings.liftAt_basis_hol_smul (v := v) (fun j ↦ K.axisTwist (g j))
    (fun j ↦ hp _ (hg j)) hbp

end Active
end GeneralChart

open Deng.GradeDet
section Words
variable [IsOpenImmersion j.hom] (x : D.Z.ratPt) (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
local notation "Iₓ" => r.generalChart h D x
local notation "Nₓ" => Fin (GeneralChart.n (Iₓ) + CrossingChart.dim (GeneralChart.C (Iₓ)))
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "Δₐ" => D.boundary.divisor
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) (chartSpace G b F.A F.q F.i₀)

/-- Twist each actual tensor word by its own integral monomial. This is a choice of
stored values, not a claim of liftability across omitted components. -/
def twistedBoundaryReading (g : (J₊) → Nₓ → ℤ) (i : J₊) (p : OffOn Δₐ W) : E₊ :=
  (Iₓ).axisTwist (g i) p • bₓ i p

local notation "bᵍ" => r.twistedBoundaryReading h D x W n d

/-- Unconditional on the full complement: even if an omitted axis has nonzero exponent,
all the word scalars are units here. Liftability is still in the actual active bundle. -/
theorem twistedBoundaryReading_liftAt_basis (g : (J₊) → Nₓ → ℤ) :
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ i, (B i).val = bᵍ g i (incₐ q) ∧ (Cᵈ).LiftAt (bᵍ g i) (incₐ q) := by
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually ((Iₓ).C.open_patch.eventually_mem (Iₓ).C.mem_patch),
    r.boundaryReading_liftAt_basis_arbitrary h D x W n d] with q hq hb
  exact FilteredReadings.liftAt_basis_hol_smul (C := Cᵈ) (v := bₓ) (p := incₐ q)
    (fun i ↦ (Iₓ).axisTwist (g i))
    (fun i ↦ (Iₓ).axisTwist_full (g i) (incₐ q) hq q.val.property) hb

/-- A liftable germ has holomorphic coordinates in the twisted words on the full
complement: divide each old coefficient by the corresponding nowhere-zero monomial. -/
theorem twistedBoundaryReading_coordinates (g : (J₊) → Nₓ → ℤ) :
    ∀ᶠ z in 𝓝 x, ∀ s : OffOn Δₐ W → E₊, (∀ᶠ p in punctOn Δₐ z W, (Cᵈ).LiftAt s p) →
      ∃ t : (J₊) → OffOn Δ W → ℂ, ∀ᶠ q in punctOn Δ z W,
        (∀ i, HolAt (t i) q) ∧ ∑ i, t i q • bᵍ g i (incₐ q) = s (incₐ q) := by
  filter_upwards [r.boundaryReading_coordinates_arbitrary h D x W n d,
    (Iₓ).C.open_patch.eventually_mem (Iₓ).C.mem_patch] with z hz hp s hs
  obtain ⟨t,ht⟩ := hz s hs
  refine ⟨fun i q ↦ t i q / (Iₓ).axisTwist (g i) q, ?_⟩
  have hn := (punct_nhds Δ z).comp (punctOn_val Δ z W)
  filter_upwards [ht,hn.eventually ((Iₓ).C.open_patch.eventually_mem hp)] with q hq hpatch
  have hu (i : J₊) := (Iₓ).axisTwist_full (g i) q hpatch q.val.property
  refine ⟨fun i ↦ (hq.1 i).div (hu i).1 (hu i).2, ?_⟩
  rw [← hq.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (t i q / (Iₓ).axisTwist (g i) q) •
    ((Iₓ).axisTwist (g i) q • bₓ i (incₐ q)) = t i q • bₓ i (incₐ q)
  rw [smul_smul, div_mul_cancel₀ _ (hu i).2]

end Words

section Extension
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
variable {Z : WindowCompletion P.O}
    (Dₐ : SheetModel π Z.j (AtlasArc F.B F.C.covering F.C.laws Z.j) d₀)
    (x : Dₐ.Z.ratPt) (W : Set Dₐ.Z.ratPt) (n : ℕ) (d : ℤ)
local notation "Iₓ" => r.generalChart h Dₐ x
local notation "Nₓ" => Fin (GeneralChart.n (Iₓ) + CrossingChart.dim (GeneralChart.C (Iₓ)))
local notation "Oₓ" => Set.toFinset (GeneralChart.omittedAxes (Iₓ))
local notation "Δ" => (Set.range Dₐ.w.hom)ᶜ
local notation "Δₐ" => Dₐ.boundary.divisor
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "T₊" => Factors n (w₊) (r.graphGradeRanks h)
local notation "J₊" => r.boundaryWords h Dₐ x (T₊) d
local notation "Cᵈ" => r.degreeReadings h Dₐ n d W
local notation "bᵍ" => r.twistedBoundaryReading h Dₐ x W n d
local notation "incₐ" => onActive Dₐ W

/-- For the actual words, first extend the untwisted lift through the omitted axes.
Multiplication by the active holomorphic unit then gives the unique twisted lift there.
This conclusion concerns germs, not the arbitrary stored values over omitted axes. -/
theorem twistedBoundaryReading_remove_omitted (hw : IsOpen W) (g : (J₊) → Nₓ → ℤ)
    (i : J₊) (hg : ∀ k ∈ (Oₓ), g i k = 0) :
    ∃ t, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p) ∧
      (∀ᶠ q in punctOn Δ x W, t (incₐ q) = bᵍ g i (incₐ q)) ∧
      ∀ v, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt v p) →
        (∀ᶠ q in punctOn Δ x W, v (incₐ q) = bᵍ g i (incₐ q)) → v =ᶠ[punctOn Δₐ x W] t := by
  obtain ⟨s,hs,he,-⟩ := r.boundaryReading_remove_omitted h Dₐ x W n d hw i
  let t := fun p : OffOn Δₐ W ↦ (Iₓ).axisTwist (g i) p • s p
  have ht : ∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p := by
    filter_upwards [hs,(Iₓ).axisTwist_active (r.generalLogData h Dₐ x) W] with p hp hu
    exact hp.hol_smul (hu _ hg).1
  have het : ∀ᶠ q in punctOn Δ x W, t (incₐ q) = bᵍ g i (incₐ q) := by
    filter_upwards [he] with q hq
    exact congrArg (fun v ↦ (Iₓ).axisTwist (g i) (incₐ q) • v) hq
  refine ⟨t,ht,het,fun v hv hev ↦ r.degreeReadings_eq_of_full h Dₐ x W n d hw hv ht ?_⟩
  filter_upwards [hev,het] with q hq hq'
  exact hq.trans hq'.symm

/-- Growth is a separate condition: even a holomorphic unit on the punctured set can
have poles at the active divisor. Only the active radius tests the extended weight. -/
theorem twistedBoundaryReading_weight_extension_iff (hw : IsOpen W) (g : (J₊) → Nₓ → ℤ)
    (i : J₊) (hg : ∀ k ∈ (Oₓ), g i k = 0) :
    (∃ t, (Cᵈ).Weight t x ∧ ∀ᶠ q in punctOn Δ x W, t (incₐ q) = bᵍ g i (incₐ q)) ↔
      ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bᵍ g i (incₐ q))‖) := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact (r.degreeReadings_weight_dense_iff h Dₐ x W n d hw ht.1 he).mp ht
  intro hb
  obtain ⟨t,ht,he,-⟩ := r.twistedBoundaryReading_remove_omitted h Dₐ x W n d hw g i hg
  exact ⟨t,(r.degreeReadings_weight_dense_iff h Dₐ x W n d hw ht he).mpr hb,he⟩

end Extension
end SelectedFrame.Restriction
end Positive.Active
end
