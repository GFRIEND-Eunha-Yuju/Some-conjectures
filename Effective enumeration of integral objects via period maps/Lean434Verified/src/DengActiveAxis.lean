import DengActiveCoframe
import DengGradeChoose

/-! # Which logarithmic axes really belong to the active boundary?

A `GeneralChart` remembers a labelled normal torus, but its `LogData` remembers only
coordinate germs. First recover the permutation of *ideals* by comparing two SNC
charts. Then test the very same based loop with both labellings. This recovers the
selection, without requiring equality of the labellings or an extra compatibility axiom.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Scheme.IdealSheafData
open scoped Classical TensorProduct nonZeroDivisors
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Positive.Active
open OrderComparison
namespace Deng.BlockRead

variable {Y : SchFT ℂ} {E : Set Y.X} {p : Y.X} {x : Y.ratPt} {m n d : ℕ}

/-- A nonunit factor of a reduced Cartier equation cannot divide the residual ideal. -/
private theorem not_le_factor (hE : SNC Y.π E) {u : Y.X.Os p} (hu : ¬ IsUnit u)
    {B : Ideal (Y.X.Os p)} (he : (boundaryIdeal E).stalk p = Ideal.span {u} * B) :
    ¬ B ≤ Ideal.span {u} := by
  intro h
  have hr : ((boundaryIdeal E).stalk p).radical = (boundaryIdeal E).stalk p := by
    have := reduced_boundaryIdeal E
    rw [← stalk_radical, ← vanishingIdeal_support, vanishingIdeal_support_of_reduced]
  have hb : B ≤ (boundaryIdeal E).stalk p := by
    rw [← hr]
    intro a ha
    rw [Ideal.mem_radical_iff, he]
    exact ⟨2, by rw [sq]; exact Ideal.mul_mem_mul (h ha) ha⟩
  have hle : (boundaryIdeal E).stalk p ≤ Ideal.span {u} * (boundaryIdeal E).stalk p :=
    he.le.trans (Ideal.mul_mono le_rfl hb)
  rw [(cuts_boundary hE.isCartier).stalk p, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_le_span_singleton] at hle
  obtain ⟨b, hb⟩ := hle
  have hreg := (cuts_boundary hE.isCartier).regular hE.isCartier p
  apply hu
  apply isUnit_of_dvd_unit _ isUnit_one
  refine ⟨b, (mul_cancel_left_mem_nonZeroDivisors hreg).mp ?_⟩
  rw [mul_one, ← mul_assoc, mul_comm _ u]
  exact hb

/-- No two distinct parameters of the reduced chart share a nonunit coordinate. -/
private theorem axis_unique (hE : SNC Y.π E) {z : Fin m → Y.X.Os p}
    (c : IsLogChart Y.π E p z) {i j : Fin m} (hi : ¬ IsUnit (z i)) (hd : z i ∣ z j) :
    i = j := by
  by_contra hn
  have he := c.eqn
  rw [← Finset.mul_prod_erase _ z (Finset.mem_univ i),
    ← Ideal.span_singleton_mul_span_singleton] at he
  apply not_le_factor hE hi he
  exact Ideal.span_singleton_le_span_singleton.mpr
    (hd.trans (Finset.dvd_prod_of_mem z (Finset.mem_erase.mpr ⟨Ne.symm hn, Finset.mem_univ j⟩)))

/-- Every nonunit coordinate contains a nonunit coordinate of the other chart. -/
private theorem axis_divisor (hE : SNC Y.π E) {w : Fin m → Y.X.Raw} {v : Fin n → Y.X.Raw}
    (hw : x ∈ logFrameLocus E w) (hv : x ∈ logFrameLocus E v) {i : Fin m}
    (hi : ¬ IsUnit (w i x.val.support)) :
    ∃ j, ¬ IsUnit (v j x.val.support) ∧ v j x.val.support ∣ w i x.val.support := by
  have hu : ∀ᶠ q in 𝓝 x.val.support, q ∉ E → IsUnit (w i q) := by
    filter_upwards [hw.2.eventually w hw.1 hE.isCartier] with q hq ho
    exact hq.isUnit_off hE.isClosed ho i
  obtain ⟨k, hk⟩ := hv.2.monomial hE.nc (hw.1 i) hu
  by_contra! h
  apply hi
  apply isUnit_of_dvd_unit hk.dvd
  apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
  intro j _
  by_cases hj : k j = 0
  · simp [hj]
  apply IsUnit.pow
  by_contra hn
  exact h j hn ((dvd_pow_self _ hj).trans
    ((Finset.dvd_prod_of_mem (fun l ↦ v l x.val.support ^ k l) (Finset.mem_univ j)).trans hk.dvd'))

/-- The nonunit coordinate ideals agree up to permutation; this is an equality of
algebraic stalk ideals, not just of zero sets on the analytic locus. -/
private theorem axis_match (hE : SNC Y.π E) {w : Fin m → Y.X.Raw} {v : Fin n → Y.X.Raw}
    (hw : x ∈ logFrameLocus E w) (hv : x ∈ logFrameLocus E v) {i : Fin m}
    (hi : ¬ IsUnit (w i x.val.support)) :
    ∃ j, ¬ IsUnit (v j x.val.support) ∧
      Ideal.span {v j x.val.support} = Ideal.span {w i x.val.support} := by
  obtain ⟨j, hj, hd⟩ := axis_divisor hE hw hv hi
  obtain ⟨l, hl, he⟩ := axis_divisor hE hv hw hj
  obtain rfl : l = i := axis_unique hE hw.2 hl (he.trans hd)
  exact ⟨j, hj, le_antisymm (Ideal.span_singleton_le_span_singleton.mpr he)
    (Ideal.span_singleton_le_span_singleton.mpr hd)⟩

/-- Compare the supplied raw coframe with a labelled `snc_coordinates_raw` coframe.
The number of normal parameters and their vanishing force all other axes to be units. -/
theorem exists_axis_labelling {ι : Type} {J : ι → Y.X.IdealSheafData}
    (hJ : Y.π.SNC J) (he : ∀ q, q ∈ E ↔ ∃ i, q ∈ (J i).support)
    (a : Fin n ≃ Scheme.Hom.active x.val.support J) {w : Fin (n + d) → Y.X.Raw}
    (hw : x ∈ logFrameLocus E w) (hn : ∀ i : Fin n, ¬ IsUnit (w (i.castAdd d) x.val.support)) :
    (∃ b : Fin n ≃ Scheme.Hom.active x.val.support J, ∀ i,
      (J (b i)).stalk x.val.support = Ideal.span {w (i.castAdd d) x.val.support}) ∧
    ∀ j : Fin d, IsUnit (w (Fin.natAdd n j) x.val.support) := by
  have hE : SNC Y.π E := ⟨ι, J, hJ, he⟩
  obtain ⟨u, t, e, v, -, -, hu, -, -, hv, -, -, hnorm, ht, -, -, -⟩ :=
    Arc.snc_coordinates_raw x hJ he a
  have step (i : Fin (n + d)) (hi : ¬ IsUnit (w i x.val.support)) :
      ∃ k : Fin n, (J (a k)).stalk x.val.support = Ideal.span {w i x.val.support} := by
    obtain ⟨j, hj, eq⟩ := axis_match hE hw hv hi
    cases j using Fin.addCases with
    | left k =>
      rw [hnorm] at eq
      exact ⟨k, (hu k).2.trans eq⟩
    | right l => exact (hj ((ht l).map (Pi.evalRingHom _ x.val.support))).elim
  choose f hf using fun i : Fin n ↦ step (i.castAdd d) (hn i)
  have uniq (i j : Fin (n + d)) (hi : ¬ IsUnit (w i x.val.support))
      (h : Ideal.span {w i x.val.support} = Ideal.span {w j x.val.support}) : i = j :=
    axis_unique hE hw.2 hi (Ideal.span_singleton_le_span_singleton.mp h.ge)
  have inj : Function.Injective f := by
    intro i j hij
    have e := uniq _ _ (hn i) ((hf i).symm.trans (by rw [hij]; exact hf j))
    exact Fin.ext (congrArg (@Fin.val (n+d)) e)
  let b := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨⟨b.trans a, hf⟩, ?_⟩
  intro j
  by_contra hj
  obtain ⟨k, hk⟩ := step _ hj
  obtain ⟨i, hi⟩ := b.surjective k
  change f i = k at hi
  rw [← hi] at hk
  have h := uniq _ _ (hn i) ((hf i).symm.trans hk)
  have e : i.val = n + j.val := congrArg Fin.val h
  omega

/-- A labelled normal parameter divides the reduced selected ideal precisely when
its component is selected. No irreducibility or unique factorization is assumed. -/
theorem selected_stalk_le_iff {J : Fin m → Y.X.IdealSheafData}
    (hJ : Y.π.SNC J) (he : ∀ q, q ∈ E ↔ ∃ i, q ∈ (J i).support)
    (S : Set (Fin m)) {i : Fin m} {u : Y.X.Os p} (hu : ¬ IsUnit u)
    (hi : (J i).stalk p = Ideal.span {u}) :
    (boundaryIdeal (locus J (Function.Embedding.subtype S))).stalk p ≤ Ideal.span {u} ↔ i ∈ S := by
  let σ := Function.Embedding.subtype S
  let K := fun j ↦ (J j).stalk p
  have ba : (boundaryIdeal (locus J σ)).stalk p = ∏ j ∈ Finset.univ.map σ, K j := by
    rw [ideal_eq hJ σ, stalk_prod, Finset.prod_map]
  rw [ba]
  constructor
  · intro h
    by_contra hn
    have hf : (boundaryIdeal E).stalk p = Ideal.span {u} * ∏ j ∈ Finset.univ.erase i, K j := by
      rw [boundaryIdeal_eq_prod hJ he, stalk_prod, ← Finset.mul_prod_erase _ K (Finset.mem_univ i),
        ← hi]
    apply not_le_factor (show SNC Y.π E from ⟨_, J, hJ, he⟩) hu hf
    have sub : Finset.univ.map σ ⊆ Finset.univ.erase i := by
      intro j hj
      obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨fun e ↦ hn (e ▸ (show σ l ∈ S from l.property)), Finset.mem_univ _⟩
    obtain ⟨b, hb⟩ := Finset.prod_dvd_prod_of_subset _ _ K sub
    rw [hb]
    exact Ideal.mul_le_left.trans h
  · intro h
    have hm : i ∈ Finset.univ.map σ := Finset.mem_map.mpr ⟨⟨i,h⟩, Finset.mem_univ _, rfl⟩
    rw [← hi]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hm)

end Deng.BlockRead

open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback

namespace PolyDisc.CrossingChart

/-- A second labelling, read from the actual normal equations, gives a certificate
for the *same* torus. The equations are needed only near the centre, not globally. -/
theorem torus_of_normal_germs {Z A : SchFT ℂ} {j : A ⟶ Z} {ι : Type}
    {J : ι → Z.X.IdealSheafData} {y : Z.ratPt} {n : ℕ} {l l' : Fin n → ι}
    (C : CrossingChart j J y l) (w : Fin n → Z.X.Raw)
    (hw : ∀ i, Z.X.RegAt y.val.support (w i) ∧ (J (l' i)).stalk y.val.support =
      Ideal.span {w i y.val.support})
    (heq : ∀ᶠ z in 𝓝 y, ∀ i, (C.e z).1 i = z.val.eval (w i))
    {s : ℝ} (hs : 0 < s) (hsρ : s < C.radius) :
    let g := fun z : Cn n ↦ C.u (z,(C.e y).2)
    let hc : ContinuousOn g (puncturedBox n C.radius) := C.hol.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz,mem_ball_self C.pos⟩)
    IsNormalTorus j J y l' (radiusTorus (onProduct hc) hs hsρ) := by
  let χ : ℂ × Cn n → A.ratPt := fun p ↦ C.u (p.2, (C.e y).2)
  have hχ : ContinuousOn χ (domain n C.radius) := C.hol.continuousOn.comp
    (continuous_snd.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h.2, mem_ball_self C.pos⟩)
  let f := fun p : Cn n ↦ (p,(C.e y).2)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hf0 : f 0 = C.e y := Prod.ext C.zero.symm rfl
  have ht := (hf.tendsto 0).eventually (C.e.open_target.eventually_mem
    (show f 0 ∈ C.e.target by rw [hf0]; exact C.e.map_source C.centre))
  have h0 : (C.e.symm ∘ f) 0 = y := by rw [Function.comp_apply, hf0, C.e.left_inv C.centre]
  have hc : ∀ᶠ p in 𝓝 (0 : Cn n), ContinuousAt (C.e.symm ∘ f) p :=
    ht.mono fun _ hp ↦ (C.e.symm_regAt hp).continuousAt.comp hf.continuousAt
  have hnear : Tendsto (C.e.symm ∘ f) (𝓝 0) (𝓝 y) := by
    have h := hc.self_of_nhds.tendsto
    rw [h0] at h
    exact h
  have hg : Nonempty (NormalGerm j J y l' χ) := by
    refine ⟨⟨w, fun i ↦ (hw i).1, fun i ↦ (hw i).2, C.e.symm ∘ f, h0, hc, ?_, ?_⟩⟩
    · filter_upwards [ht, hnear.eventually heq] with p hp h i
      rw [← h, Function.comp_apply, C.e.right_inv hp]
    · filter_upwards [Metric.ball_mem_nhds (0 : Cn n) C.pos] with p hp hn
      exact C.left _ ⟨fun i ↦ ⟨hn i, (pi_norm_lt_iff (x := p) C.pos).mp
        (mem_ball_zero_iff.mp hp) i⟩, mem_ball_self C.pos⟩
  exact radiusTorus_normal hχ hg.some hs hsρ

end PolyDisc.CrossingChart

namespace SheetModel
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {k : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (P : SheetModel π j test k)

theorem active_subset_w : P.boundary.divisor ⊆ (Set.range P.w.hom)ᶜ := by
  rw [← complement_of_square P.square]; exact P.boundary.subset

theorem snc_w_compl : SNC P.Z.π (Set.range P.w.hom)ᶜ := by
  rw [← complement_of_square P.square]; exact P.full_snc

end SheetModel

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Descent LocalFrames Deng.GradedFrame Deng.BlockRead
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "Δₐ" => D.boundary.divisor
local notation "I₀" => r.generalChart h D

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

/-- The omitted directions in the analytic chart, indexed as in the logarithmic basis. -/
def omittedAxes : Set (Fin (I.n + I.C.dim)) :=
  {k | ∃ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected ∧ i.castAdd I.C.dim = k}

namespace LogData
variable {I} (d : I.LogData)

omit [IsOpenImmersion j.hom] in
theorem normal_eval : ∀ᶠ z in 𝓝 x, ∀ i : Fin I.n,
    (I.C.e z).1 i = z.val.eval (d.w (i.castAdd I.C.dim)) := by
  filter_upwards [d.near] with z hz i
  have e := congrFun hz.2 (i.castAdd I.C.dim)
  rw [Pi.sub_apply, d.van _ (Mixed.normal_mem i), sub_zero] at e
  simpa only [t, crossingCoord, Mixed.join, Fin.append_left, logFrameCoords] using e.symm

omit [IsOpenImmersion j.hom] in
theorem normal_nonunit (i : Fin I.n) : ¬ IsUnit (d.w (i.castAdd I.C.dim) x.val.support) := by
  intro hu
  have hn := (x.val.eval_ne_zero_iff (d.w (i.castAdd I.C.dim))).mpr hu
  exact hn ((d.normal_eval.self_of_nhds i).symm.trans (congrFun I.C.zero i))

/-- The ideal labelling can differ from the original one. Both test exactly the
same axis in the same based torus, so they agree on the selection predicate. -/
theorem labelled_selection :
    (∃ σ : Fin I.n ≃ Scheme.Hom.active x.val.support D.boundary.J, ∀ i,
      (D.boundary.J (σ i)).stalk x.val.support = Ideal.span {d.w (i.castAdd I.C.dim) x.val.support} ∧
      ((σ i).val ∉ D.boundary.selected ↔ (I.ι i).val ∉ D.boundary.selected)) ∧
    ∀ j : Fin I.C.dim, IsUnit (d.w (Fin.natAdd I.n j) x.val.support) := by
  have hs : D.Z.π.SNC D.boundary.J := by rw [← D.μ.over]; exact D.boundary.hs
  have he : ∀ q, q ∈ Δ ↔ ∃ i, q ∈ (D.boundary.J i).support := by
    rw [← complement_of_square D.square]; exact D.boundary.support
  obtain ⟨⟨σ,hσ⟩,ht⟩ := exists_axis_labelling hs he I.ι d.near.self_of_nhds.1 d.normal_nonunit
  refine ⟨⟨σ, ?_⟩, ht⟩
  have hn := I.C.torus_of_normal_germs (l' := fun i ↦ (σ i).val)
    (fun i ↦ d.w (i.castAdd I.C.dim)) (fun i ↦ ⟨d.near.self_of_nhds.1.1 _, hσ i⟩)
    d.normal_eval I.m.hs I.m.hsρ
  let u := axisProduct D I.ι I.C
  let q := r.route ((D.v ≫ π).pt (u (PolyDisc.base I.n I.m.hs I.m.hsρ)))
  intro i
  exact ⟨hσ i, (r.lifted_axis_eq_one_iff_omitted D σ I.m.hs I.m.hsρ u hn q i).symm.trans
    (r.lifted_axis_eq_one_iff_omitted D I.ι I.m.hs I.m.hsρ u (I.C.torus I.m.hs I.m.hsρ) q i)⟩

/-- The exact omitted-branch test for each normal axis of the actual chart. -/
theorem ordinaryAxes_castAdd_iff (i : Fin I.n) :
    i.castAdd I.C.dim ∈ ordinaryAxes Δₐ x.val.support (fun k ↦ d.w k x.val.support) ↔
      (I.ι i).val ∉ D.boundary.selected := by
  obtain ⟨σ, hσ⟩ := d.labelled_selection.1
  have hs : D.Z.π.SNC D.boundary.J := by rw [← D.μ.over]; exact D.boundary.hs
  have he : ∀ q, q ∈ Δ ↔ ∃ i, q ∈ (D.boundary.J i).support := by
    rw [← complement_of_square D.square]; exact D.boundary.support
  exact (not_congr (selected_stalk_le_iff hs he D.boundary.selected (d.normal_nonunit i)
    (hσ i).1)).trans (hσ i).2

theorem ordinaryAxes_natAdd (j : Fin I.C.dim) :
    Fin.natAdd I.n j ∉ ordinaryAxes Δₐ x.val.support (fun k ↦ d.w k x.val.support) := by
  intro hn
  apply hn
  rw [Ideal.span_singleton_eq_top.mpr (d.labelled_selection.2 j)]
  exact le_top

theorem ordinaryAxes_eq :
    ordinaryAxes Δₐ x.val.support (fun k ↦ d.w k x.val.support) = I.omittedAxes := by
  ext k
  constructor
  · cases k using Fin.addCases with
    | left i => exact fun hi ↦ ⟨i, (d.ordinaryAxes_castAdd_iff i).mp hi, rfl⟩
    | right j => exact fun hj ↦ (d.ordinaryAxes_natAdd j hj).elim
  · rintro ⟨i, hi, rfl⟩
    exact (d.ordinaryAxes_castAdd_iff i).mpr hi

omit [IsOpenImmersion j.hom] in
/-- The multiplier is the very germ of the centred normal coordinate, not
just an associate of it or its value at the crossing. -/
theorem normal_germ (i : Fin I.n) :
    (D.Z.π.anHolMap cxPt) x (d.w (i.castAdd I.C.dim) x.val.support) =
      HolSheaf.germ (fun z ↦ I.t z (i.castAdd I.C.dim)) x := by
  refine (D.Z.π.anHolMap_apply (x := x) (d.near.self_of_nhds.1.1 (i.castAdd I.C.dim))).trans ?_
  apply holGerm_congr
  filter_upwards [d.near] with z hz
  have e := congrFun hz.2 (i.castAdd I.C.dim)
  rw [Pi.sub_apply, d.van _ (Mixed.normal_mem i), sub_zero] at e
  exact e

theorem forall_ordinaryAxes_iff (Q : Fin (I.n + I.C.dim) → Prop) :
    (∀ k ∈ ordinaryAxes Δₐ x.val.support (fun j ↦ d.w j x.val.support), Q k) ↔
      ∀ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected → Q (i.castAdd I.C.dim) := by
  rw [d.ordinaryAxes_eq]
  exact ⟨fun h i hi ↦ h _ ⟨i,hi,rfl⟩, by rintro h k ⟨i,hi,rfl⟩; exact h i hi⟩

theorem forall_dvd_iff (f : Fin (I.n + I.C.dim) → (HolSheaf D.Z.ratPt) x) :
    (∀ k ∈ ordinaryAxes Δₐ x.val.support (fun j ↦ d.w j x.val.support),
      (D.Z.π.anHolMap cxPt) x (d.w k x.val.support) ∣ f k) ↔
    ∀ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected →
      HolSheaf.germ (fun z ↦ I.t z (i.castAdd I.C.dim)) x ∣ f (i.castAdd I.C.dim) := by
  rw [d.forall_ordinaryAxes_iff]
  simp only [d.normal_germ]

/-- The image criterion in the actual algebraic log basis of the chart. -/
theorem mem_range_alg_iff (v : logCotangent D.Z.π Δ x.val.support) :
    v ∈ LinearMap.range (activeToFullAlg D.active_subset_w x.val.support) ↔
    ∀ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected →
      d.w (i.castAdd I.C.dim) x.val.support ∣
        (logChartBasis D.snc_w_compl.nc d.near.self_of_nhds.1.2).repr v (i.castAdd I.C.dim) := by
  rw [activeToFullAlg_mem_range_iff D.active_subset_w D.active_snc D.snc_w_compl
    d.near.self_of_nhds.1.2]
  exact d.forall_ordinaryAxes_iff _

/-- Only omitted normal coefficients must be divisible, in the analytic local
ring and in the actual (unshifted full) logarithmic coframe of the chart. -/
theorem mem_range_iff (v : ((D.Z.π.anHolMap cxPt).pullMod (logCotangent D.Z.π Δ)) x) :
    v ∈ LinearMap.range (activeToFull D.active_subset_w x) ↔
    ∀ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected →
      HolSheaf.germ (fun z ↦ I.t z (i.castAdd I.C.dim)) x ∣
        (logCoframe D.snc_w_compl d.near.self_of_nhds.1.2).repr v (i.castAdd I.C.dim) := by
  rw [activeToFull_mem_range_iff D.active_subset_w D.active_snc D.snc_w_compl
    d.near.self_of_nhds.1.2]
  exact d.forall_dvd_iff _

/-- One fixed choice works on a neighbourhood; no boundary enumeration at
neighbouring points is needed. -/
theorem activeFrameLocus_mem_nhds : activeFrameLocus Δₐ Δ d.w I.omittedAxes ∈ 𝓝 x := by
  rw [← d.ordinaryAxes_eq]
  exact Deng.BlockRead.activeFrameLocus_mem_nhds D.active_subset_w D.active_snc D.snc_w_compl
    d.near.self_of_nhds.1

/-- An elimination form for a single index supplied by a coefficient test. -/
theorem mem_ordinaryAxes_iff (k : Fin (I.n + I.C.dim)) :
    k ∈ ordinaryAxes Δₐ x.val.support (fun j ↦ d.w j x.val.support) ↔
      ∃ i : Fin I.n, (I.ι i).val ∉ D.boundary.selected ∧ i.castAdd I.C.dim = k := by
  rw [d.ordinaryAxes_eq]; rfl

end LogData
end GeneralChart

namespace ChartLift.Logged
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    {C : r.ChartLift h D x p b₁ l} {C' : r.ChartLift h D x (p-1) b₂ l₂} (N : C.Logged C')
local notation "𝒜" => r.generalSystem h D

/-- The divisibility test on each row of the actual logarithmic matrix, with
no assumption on its holomorphic coefficients or on its values on a divisor. -/
theorem coeff_dvd_iff (j : Fin l) (u : Fin l₂) :
    (∀ k ∈ ordinaryAxes Δₐ x.val.support (fun k ↦ N.chart.w k x.val.support),
      (D.Z.π.anHolMap cxPt) x (N.chart.w k x.val.support) ∣
        HolSheaf.germ (N.chart.coeff (𝒜).snc j u k) x) ↔
    ∀ i : Fin (I₀ x).n, ((I₀ x).ι i).val ∉ D.boundary.selected →
      HolSheaf.germ (fun z ↦ (I₀ x).t z (i.castAdd (I₀ x).C.dim)) x ∣
        HolSheaf.germ (N.chart.coeff (𝒜).snc j u (i.castAdd (I₀ x).C.dim)) x :=
  N.data.forall_dvd_iff (fun k ↦ HolSheaf.germ (N.chart.coeff (𝒜).snc j u k) x)

end ChartLift.Logged

#print axioms Deng.BlockRead.exists_axis_labelling
#print axioms Deng.BlockRead.selected_stalk_le_iff
#print axioms PolyDisc.CrossingChart.torus_of_normal_germs
#print axioms GeneralChart.LogData.labelled_selection
#print axioms GeneralChart.LogData.ordinaryAxes_castAdd_iff
#print axioms GeneralChart.LogData.ordinaryAxes_natAdd
#print axioms GeneralChart.LogData.ordinaryAxes_eq
#print axioms GeneralChart.LogData.mem_ordinaryAxes_iff
#print axioms GeneralChart.LogData.normal_germ
#print axioms GeneralChart.LogData.forall_dvd_iff
#print axioms GeneralChart.LogData.mem_range_alg_iff
#print axioms GeneralChart.LogData.mem_range_iff
#print axioms GeneralChart.LogData.activeFrameLocus_mem_nhds
#print axioms ChartLift.Logged.coeff_dvd_iff

end SelectedFrame.Restriction
end Positive.Active
end
