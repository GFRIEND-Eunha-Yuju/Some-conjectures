import HiggsGeneralGlue
import DengLimitRank

/-! # Extending the filtration in the general-monodromy lattice

The filtration is defined by incidence on the complement, not by assigning a
flag to a boundary point. Its stalks and descent do not require a rank test.
For local freeness we use normalized columns, obtained by interpolation and
removal on a full crossing chart. The rank test is on the full gauge.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.GeneralSNC.Descent
variable {Y : SchFT ℂ} {E : Set Y.X} {k d : ℕ} {x : Y.ratPt}

/-- Incidence with a moving subspace, invariant under changing the punctured
representative. Nothing is required of `P` on the divisor. -/
def incident (E : Set Y.X) (P : Y.ratPt → Submodule ℂ (Cn k)) (x : Y.ratPt) :
    Submodule (HolOs x) (Ambient E k x) where
  carrier := {u | ∃ v, germAt E x v = u ∧ ∀ᶠ z in punct E x, v z.val ∈ P z.val}
  zero_mem' := ⟨0,Germ.coe_zero,Eventually.of_forall fun z ↦ (P z.val).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact ⟨v+w,Germ.coe_add _ _,(hv.and hw).mono fun z hz ↦ (P z.val).add_mem hz.1 hz.2⟩
  smul_mem' := by
    rintro c _ ⟨v,rfl,hv⟩
    exact ⟨fun z ↦ c.rep z • v z,Germ.coe_smul' (fun p : OffOn E Set.univ ↦ c.rep p.val.val)
      (fun p ↦ v p.val.val),hv.mono fun z hz ↦ (P z.val).smul_mem _ hz⟩

theorem germAt_incident (P : Y.ratPt → Submodule ℂ (Cn k)) (v : Y.ratPt → Cn k) :
    germAt E x v ∈ incident E P x ↔ ∀ᶠ z in punct E x, v z.val ∈ P z.val := by
  refine ⟨?_,fun h ↦ ⟨v,rfl,h⟩⟩
  rintro ⟨w,hw,h⟩
  filter_upwards [germ_eq.mp hw,h] with z hz hz' using hz ▸ hz'

theorem punct_near {Q : Y.ratPt → Prop} (h : ∀ᶠ z in punct E x, Q z.val) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in punct E y, Q z.val := by
  simp only [punct,away,eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

namespace System
variable (S : System E k) (P : Y.ratPt → Submodule ℂ (Cn k))

/-- Intersection of the zero-weight lattice with the punctured filtration.
Openness is proved by continuing the *same* representative to nearby centres. -/
def prolong : S.bundle.Sub where
  stalk y := (incident E P y).comap (S.lattice y).subtype
  isOpen := by
    intro U s hs y hy hx
    obtain ⟨t,ht,he⟩ := Sheets.Good.exists_extend hs
    obtain ⟨v,hv⟩ := S.data.regAt_modSh.mp (ht hy.down)
    have h : germAt E y v ∈ incident E P y := by
      rw [hv.self_of_nhds,he y hy]; exact hx
    obtain ⟨W,hw,hW⟩ := TopSite.exists_open_forall
      (hv.and (punct_near (E := E) (Q := fun z ↦ v z ∈ P z) ((germAt_incident P v).mp h)))
    refine ⟨U ⊓ W,⟨hy.down,hw⟩,inf_le_left.hom,rfl,?_⟩
    intro z hz
    have hi := hW z hz.down.2
    exact ⟨v,hi.1.trans (congrArg Subtype.val (he z _)),hi.2⟩

theorem mem_prolong {u : S.lattice x} {v : Y.ratPt → Cn k} (hv : germAt E x v = u.val) :
    u ∈ S.prolong P x ↔ ∀ᶠ z in punct E x, v z.val ∈ P z.val := by
  change u.val ∈ incident E P x ↔ _
  rw [← hv,germAt_incident]

theorem prolong_mono {Q : Y.ratPt → Submodule ℂ (Cn k)}
    (h : ∀ z : Y.ratPt, z.val.support ∉ E → P z ≤ Q z) : S.prolong P ≤ S.prolong Q := by
  refine ModSh.Sub.le_def.mpr fun y u hu ↦ ?_
  obtain ⟨v,hv,_⟩ := S.represented u
  exact (S.mem_prolong Q hv).mpr (((S.mem_prolong P hv).mp hu).mono fun z hz ↦ h z.val z.property hz)

theorem prolong_eq_top (h : ∀ z : Y.ratPt, z.val.support ∉ E → P z = ⊤) :
    S.prolong P = ⊤ := by
  refine top_unique (ModSh.Sub.le_def.mpr fun y u _ ↦ ?_)
  obtain ⟨v,hv,_⟩ := S.represented u
  apply (S.mem_prolong P hv).mpr
  exact Eventually.of_forall fun z ↦ (h z.val z.property).symm ▸ Submodule.mem_top

theorem prolong_eq_bot (h : ∀ z : Y.ratPt, z.val.support ∉ E → P z = ⊥) :
    S.prolong P = ⊥ := by
  refine bot_unique (ModSh.Sub.le_def.mpr fun y u hu ↦ ?_)
  obtain ⟨v,hv,_⟩ := S.represented u
  change (show S.lattice y from u) = 0
  apply Subtype.ext
  refine hv.symm.trans (((germ_eq (w := 0)).mpr ?_).trans Germ.coe_zero)
  filter_upwards [(S.mem_prolong P hv).mp hu] with z hz
  rw [h z.val z.property] at hz
  exact hz

variable (i j : Y.ratPt)

theorem coords_mem (hi : x ∈ (S.chart i).U) (u : Fin k → HolOs x) :
    S.coords i x u ∈ S.prolong P x ↔
      ∀ᶠ z in punct E x, (S.chart i).basis z.val (repVec u z.val) ∈ P z.val :=
  S.mem_prolong P (v := fun z ↦ (S.chart i).basis z (repVec u z)) (S.coords_val i hi u).symm

/-- Comparison on overlaps on actual holomorphic germs, also at a crossing. -/
theorem change_mem_prolong (u : model Y k x) :
    S.frame j x (S.change i j x u) ∈ S.prolong P x ↔ S.frame i x u ∈ S.prolong P x := by
  rw [change,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

/-- A holomorphic vector in chart coordinates gives an actual regular
section of the lattice. -/
def liftVec (v : Y.ratPt → Cn k) : S.bundle.Raw := fun y ↦
  S.coords i y (fun b ↦ holGerm y (fun z ↦ v z b))

theorem liftVec_val (hi : x ∈ (S.chart i).U) {v : Y.ratPt → Cn k} (hv : HolAt v x) :
    (show S.lattice x from S.liftVec i v x).val = germAt E x (fun y ↦ (S.chart i).basis y (v y)) := by
  rw [liftVec,S.coords_val i hi,Patch.read_apply,germ_eq]
  filter_upwards [(punct_nhds E x).eventually (repVec_germ hv)] with z hz using
    congrArg ((S.chart i).basis z.val) hz

theorem liftVec_reg (hi : x ∈ (S.chart i).U) {v : Y.ratPt → Cn k} (hv : HolAt v x) :
    S.bundle.RegAt x (S.liftVec i v) := by
  apply S.data.regAt_modSh.mpr
  refine ⟨fun y ↦ (S.chart i).basis y (v y),?_⟩
  filter_upwards [(S.chart i).op.eventually_mem hi,hv.eventually] with z hz hz' using
    (S.liftVec_val i hz hz').symm

private theorem germAt_sum (v : Fin d → Y.ratPt → Cn k) (c : Fin d → HolOs x) (T : Finset (Fin d)) :
    germAt E x (fun z ↦ ∑ b ∈ T, (c b).rep z • v b z) = ∑ b ∈ T, c b • germAt E x (v b) := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Germ.coe_zero
  | @insert a T hn ih =>
    simp only [Finset.sum_insert hn,← ih]
    exact (Germ.coe_add (fun p : OffOn E Set.univ ↦ (c a).rep p.val.val • v a p.val.val)
      (fun p ↦ ∑ b ∈ T, (c b).rep p.val.val • v b p.val.val)).trans
      (congrArg (· + _) (Germ.coe_smul' (fun p : OffOn E Set.univ ↦ (c a).rep p.val.val)
        (fun p ↦ v a p.val.val)))

/-- A test for a relation among the extended generators, using only their
punctured values. -/
theorem liftVec_sum_iff (hi : x ∈ (S.chart i).U) {v : Fin d → Y.ratPt → Cn k}
    (hv : ∀ b, HolAt (v b) x) (c : Fin d → HolOs x) (u : Fin k → HolOs x) :
    (∑ b, c b • (show S.lattice x from S.liftVec i (v b) x)) = S.coords i x u ↔
      ∀ᶠ z in punct E x, (∑ b, (c b).rep z.val • v b z.val) = repVec u z.val := by
  let B := (S.chart i).basis
  change (∑ b, c b • (show S.lattice x from S.liftVec i (v b) x)) = _ ↔ _
  rw [← Subtype.val_inj, S.coords_val i hi,Patch.read_apply]
  rw [show (∑ b, c b • (show S.lattice x from S.liftVec i (v b) x)).val =
      ∑ b, c b • germAt E x (fun z ↦ B z (v b z)) by
    change (S.lattice x).subtype _ = _
    rw [map_sum]; apply Finset.sum_congr rfl
    intro b _
    rw [map_smul]; exact congrArg (c b • ·) (S.liftVec_val i hi (hv b))]
  rw [← germAt_sum (v := fun b z ↦ B z (v b z)),germ_eq]
  simp only [B,← map_smul,← map_sum,EmbeddingLike.apply_eq_iff_eq]

/-- The same constant rows read all the coefficients, but only on the
punctured set. In particular the definition asks for no such boundary test. -/
def Normal (L : Cn k →ₗ[ℂ] Cn d) (v : Fin d → Y.ratPt → Cn k) (z : Y.ratPt) : Prop :=
  (∀ b, L (v b z) = Pi.basisFun ℂ (Fin d) b) ∧
  (∀ w, (S.chart i).basis z w ∈ P z ↔ w ∈ Submodule.span ℂ (Set.range (fun b ↦ v b z)))

theorem Normal.expand {S : System E k} {P : Y.ratPt → Submodule ℂ (Cn k)}
    {i : Y.ratPt} {L : Cn k →ₗ[ℂ] Cn d} {v : Fin d → Y.ratPt → Cn k}
    (hn : S.Normal P i L v x) (w : Cn k) (hw : (S.chart i).basis x w ∈ P x) :
    ∑ b, L w b • v b x = w := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((hn.2 w).mp hw)
  have e : L (∑ b, c b • v b x) = c := by
    rw [map_sum]
    simp only [map_smul,hn.1]
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin d)).sum_repr c
  rw [e]

include S in
private theorem coeff_zero {c : HolOs x} (h : ∀ᶠ z in punct E x, c.rep z.val = 0) :
    c = 0 := by
  apply punctureHom_injective S.snc isOpen_univ (Set.mem_univ x)
  rw [map_zero,← Germ.coe_zero]
  exact Germ.coe_eq.mpr ((punctOn_val E x Set.univ).eventually h)

variable {L : Cn k →ₗ[ℂ] Cn d} {v : Fin d → Y.ratPt → Cn k}

/-- No layer of generators has been assumed to survive on the boundary.
Their independence over the local ring is detected on the complement. -/
theorem liftVec_independent (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val) :
    LinearIndependent (HolOs x) (fun b ↦ (show S.lattice x from S.liftVec i (v b) x)) := by
  refine Fintype.linearIndependent_iff.mpr fun c he b ↦ S.coeff_zero ?_
  rw [← (S.coords i x).map_zero] at he
  have h0 : repVec (0 : Fin k → HolOs x) =ᶠ[𝓝 x] 0 := by
    have e := repVec_germ (k := k) (x := x) (v := fun _ ↦ 0) regAt_const
    have hz : (fun i : Fin k ↦ holGerm x (fun _ ↦ (0 : Cn k) i)) = 0 := by
      funext i; simp
    rw [hz] at e
    exact e
  filter_upwards [hn,(S.liftVec_sum_iff i hi hv c 0).mp he,(punct_nhds E x).eventually h0]
    with z hz hz' h0'
  have hli : LinearIndependent ℂ (fun b ↦ v b z.val) := by
    apply LinearIndependent.of_comp L
    rw [show L ∘ (fun b ↦ v b z.val) = ⇑(Pi.basisFun ℂ (Fin d)) from funext hz.1]
    exact (Pi.basisFun ℂ (Fin d)).linearIndependent
  exact Fintype.linearIndependent_iff.mp hli (fun j ↦ (c j).rep z.val) (hz'.trans h0') b

/-- In each extended step the coefficients are the germs of the constant
readout applied to the corrected coordinates of the given section. -/
theorem liftVec_expand (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val) (u : Fin k → HolOs x)
    (hu : S.coords i x u ∈ S.prolong P x) :
    ∑ b, holGerm x (fun z ↦ L (repVec u z) b) •
      (show S.lattice x from S.liftVec i (v b) x) = S.coords i x u := by
  have hL : HolAt (fun z ↦ L (repVec u z)) x :=
    (holAt_of_analyticAt (L.toContinuousLinearMap.analyticAt _)).comp (hol_repVec u)
  apply (S.liftVec_sum_iff i hi hv _ u).mpr
  filter_upwards [hn,(S.coords_mem P i hi u).mp hu,(punct_nhds E x).eventually (repVec_germ hL)]
    with z hz hz' he
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) (hz.expand _ hz')
  exact congrArg (· • v b z.val) (congrFun he b)

/-- A single family of sections which is a basis simultaneously at all
nearby centres. Membership and the basis property are both proved. -/
theorem bases_of_normal (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val) :
    ∃ s : Fin d → (S.prolong P).mod.Raw, (∀ b, (S.prolong P).mod.RegAt x (s b)) ∧
      ∀ᶠ y in 𝓝 x, (∀ b, (s b y).val = S.liftVec i (v b) y) ∧
        ∃ e : Basis (Fin d) (HolOs y) ((S.prolong P).mod y), ∀ b, e b = s b y := by
  have hn' := punct_near (E := E) (Q := S.Normal P i L v) hn
  have hnear := (((S.chart i).op.eventually_mem hi).and (eventually_all.mpr fun b ↦
    (hv b).eventually)).and hn'
  let s (b : Fin d) : (S.prolong P).mod.Raw := fun y ↦
    if h : S.liftVec i (v b) y ∈ S.prolong P y then ⟨_,h⟩ else 0
  have hs : ∀ᶠ y in 𝓝 x, ∀ b, (s b y).val = S.liftVec i (v b) y := by
    filter_upwards [hnear] with y hy b
    have hmem : S.liftVec i (v b) y ∈ S.prolong P y := by
      apply (S.mem_prolong P (S.liftVec_val i hy.1.1 (hy.1.2 b)).symm).mpr
      filter_upwards [hy.2] with z hz
      exact (hz.2 _).mpr (Submodule.subset_span (Set.mem_range_self b))
    simp only [s,dite_eq_left hmem]
  refine ⟨s,fun b ↦ ?_,?_⟩
  · change S.bundle.RegAt x (fun y ↦ (s b y).val)
    exact (S.liftVec_reg i hi (hv b)).congr (hs.mono fun _ hy ↦ (hy b).symm)
  filter_upwards [hs,hnear] with y he hy
  refine ⟨he,?_⟩
  let f : (S.prolong P).mod y →ₗ[HolOs y] S.lattice y := (S.prolong P y).subtype
  have hf : Function.Injective f := Subtype.val_injective
  have hli : LinearIndependent (HolOs y) (fun b ↦ s b y) := by
    apply LinearIndependent.of_comp f
    rw [show f ∘ (fun b ↦ s b y) = (fun b ↦ (show S.lattice y from S.liftVec i (v b) y)) from funext he]
    exact S.liftVec_independent P i hy.1.1 hy.1.2 hy.2
  have hsp : ⊤ ≤ Submodule.span (HolOs y) (Set.range (fun b ↦ s b y)) := by
    intro w _
    let u := (S.coords i y).symm (f w)
    have hu : S.coords i y u = f w := (S.coords i y).apply_symm_apply _
    have hw : S.coords i y u ∈ S.prolong P y := hu.symm ▸ w.property
    apply (Submodule.mem_span_range_iff_exists_fun (HolOs y)).mpr
    refine ⟨fun b ↦ holGerm y (fun z ↦ L (repVec u z) b),hf ?_⟩
    rw [map_sum]
    simp only [map_smul,show ∀ b, f (s b y) = S.liftVec i (v b) y from he]
    exact (S.liftVec_expand P i hy.1.1 hy.1.2 hy.2 u hw).trans hu
  exact ⟨Basis.mk hli hsp,fun _ ↦ by simp⟩

theorem freeAt_of_normal (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val) :
    (S.prolong P).mod.FreeAt x (Fin d) := by
  obtain ⟨s,hs,hb⟩ := S.bases_of_normal P i hi hv hn
  exact ModSh.freeAt_iff_basis.mpr ⟨s,hs,hb.mono fun _ h ↦ h.2⟩

end System
end Higgs.Plucker.GeneralSNC.Descent

namespace Higgs.Plucker.GeneralSNC.Descent.System
variable {Y : SchFT ℂ} {E : Set Y.X} {k : ℕ} (S : System E k)
    (P : Y.ratPt → Submodule ℂ (Cn k))

/-- The intersection with the open filtration commutes with taking sections:
no generators, even at a single point, are needed here. -/
theorem prolong_section_iff (W : TopologicalSpace.Opens Y.ratPt) (v : Y.ratPt → Cn k) :
    (∃! s : (S.prolong P).mod.Sec W, ∀ y, ∀ hy : y ∈ W,
      (show S.lattice y from (s y ⟨hy⟩).val).val = germAt E y v) ↔
    ∀ y ∈ W, germAt E y v ∈ S.lattice y ∧ ∀ᶠ z in punct E y, v z.val ∈ P z.val := by
  constructor
  · rintro ⟨s,hs,_⟩ y hy
    have he := (hs y hy).symm
    exact ⟨he.symm ▸ (show S.lattice y from (s y ⟨hy⟩).val).property,
      (S.mem_prolong P he).mp (s y ⟨hy⟩).property⟩
  · intro hv
    let u (y) (hy : y ∈ W) : S.lattice y := ⟨_,(hv y hy).1⟩
    have hu (y) (hy : y ∈ W) : u y hy ∈ S.prolong P y :=
      (S.mem_prolong P (u := u y hy) (v := v) rfl).mpr (hv y hy).2
    let t : (S.prolong P).mod.Raw := fun y ↦ if hy : y ∈ W then ⟨u y hy,hu y hy⟩ else 0
    have he (y) (hy : y ∈ W) : (show S.lattice y from (t y).val).val = germAt E y v := by
      simp only [t,dite_eq_left hy]; rfl
    have ht : (S.prolong P).mod.RegOn W t := by
      intro x hx
      change S.bundle.RegAt x (fun y ↦ (t y).val)
      apply S.data.regAt_modSh.mpr
      exact ⟨v,(W.isOpen.eventually_mem hx).mono fun y hy ↦ (he y hy).symm⟩
    refine ⟨(S.prolong P).mod.sheets.mkSec _ ht.good,he,?_⟩
    intro s hs
    apply Sheets.Hom.ext
    funext y hy
    exact Subtype.ext (Subtype.ext ((hs y hy.down).trans (he y hy.down).symm))

theorem prolong_section_pointwise (W : TopologicalSpace.Opens Y.ratPt) (v : Y.ratPt → Cn k) :
    (∃! s : (S.prolong P).mod.Sec W, ∀ y, ∀ hy : y ∈ W,
      (show S.lattice y from (s y ⟨hy⟩).val).val = germAt E y v) ↔
    ∀ y ∈ W, germAt E y v ∈ S.lattice y ∧ (y.val.support ∉ E → v y ∈ P y) := by
  refine (S.prolong_section_iff P W v).trans ⟨?_,?_⟩
  · intro h y hy
    refine ⟨(h y hy).1,fun he ↦ ?_⟩
    have h' := (h y hy).2
    simp only [punct,away,eventually_comap] at h'
    exact h'.self_of_nhdsWithin he ⟨y,he⟩ rfl
  · intro h y hy
    refine ⟨(h y hy).1,?_⟩
    filter_upwards [punct_mem _ (W.isOpen.mem_nhds hy)] with z hz using (h z.val hz).2 z.property

/-! ## Holomorphic matrices comparing normalized generators -/
section GeneratorChange
variable {P} {d e f : ℕ} (i j l : Y.ratPt) {x : Y.ratPt}
  {Q T : Y.ratPt → Submodule ℂ (Cn k)} {L : Cn k →ₗ[ℂ] Cn d}
  {N : Cn k →ₗ[ℂ] Cn e} {R : Cn k →ₗ[ℂ] Cn f}
  {v : Fin d → Y.ratPt → Cn k} {w : Fin e → Y.ratPt → Cn k} {u : Fin f → Y.ratPt → Cn k}

/-- Matrix for a change of generators, possibly rectangular for an inclusion
of different filtration steps. The target readout acts on the *holomorphic*
coordinates in the target chart, not on values assigned along the divisor. -/
def generatorChange (v : Fin d → Y.ratPt → Cn k) (N : Cn k →ₗ[ℂ] Cn e) (x : Y.ratPt) :
    Matrix (Fin e) (Fin d) (HolOs x) := Matrix.of fun b a ↦
  holGerm x (fun z ↦ N (repVec ((S.coords j x).symm (S.liftVec i (v a) x)) z) b)

theorem generatorChange_punct (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hv : ∀ a, HolAt (v a) x) (N : Cn k →ₗ[ℂ] Cn e) (a : Fin d) :
    ∀ᶠ z in punct E x, repVec (fun b ↦ S.generatorChange i j v N x b a) z.val =
      N (((S.chart j).basis z.val).symm ((S.chart i).basis z.val (v a z.val))) := by
  let c := (S.coords j x).symm (S.liftVec i (v a) x)
  have he : (S.chart j).read x c = germAt E x (fun z ↦ (S.chart i).basis z (v a z)) := by
    rw [← S.coords_val j hj,show S.coords j x c = S.liftVec i (v a) x from
      (S.coords j x).apply_symm_apply _]
    exact S.liftVec_val i hi (hv a)
  rw [Patch.read_apply,germ_eq] at he
  have hN : HolAt (fun z ↦ N (repVec c z)) x :=
    (holAt_of_analyticAt (N.toContinuousLinearMap.analyticAt _)).comp (hol_repVec c)
  filter_upwards [he,(punct_nhds E x).eventually (repVec_germ hN)] with z hz hz'
  exact hz'.trans (congrArg N ((LinearEquiv.eq_symm_apply _).mpr hz))

/-- These are the germs of a single holomorphic matrix on the overlap,
not a collection of unrelated stalkwise comparisons. -/
theorem generatorChange_reg (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hv : ∀ a, HolAt (v a) x) (N : Cn k →ₗ[ℂ] Cn e) (b : Fin e) (a : Fin d) :
    (HolSheaf Y.ratPt).RegAt x (fun y ↦ S.generatorChange i j v N y b a) := by
  let c := S.generatorChange i j v N x b a
  let f (z : Y.ratPt) := N (((S.chart j).basis z).symm ((S.chart i).basis z (v a z))) b
  have hc : ∀ᶠ z in punct E x, c.rep z.val = f z.val :=
    (S.generatorChange_punct i j hi hj hv N a).mono fun _ hz ↦ congrFun hz b
  refine HolSheaf.regAt_iff.mpr ⟨c.rep,c.holAt_rep,?_⟩
  filter_upwards [(S.chart i).op.eventually_mem hi,(S.chart j).op.eventually_mem hj,
    eventually_all.mpr (fun a ↦ (hv a).eventually),c.holAt_rep.eventually,
    punct_near (Q := fun z ↦ c.rep z = f z) hc] with y hyi hyj hyv hy hcy
  have he := (holGerm_eq_iff (holGerm y c.rep).holAt_rep hy).mp (HolOs.holGerm_rep _)
  apply punctureHom_injective S.snc isOpen_univ (Set.mem_univ y)
  apply Germ.coe_eq.mpr
  have hval := punctOn_val E y Set.univ
  filter_upwards [((punct_nhds E y).comp hval).eventually he,hval.eventually hcy,
    hval.eventually (S.generatorChange_punct i j hyi hyj hyv N a)] with z hz hz' hN
  exact (hz.trans hz').trans (congrFun hN b).symm

/-- The matrix computes the actual inclusion in the ambient zero-weight
stalk. Its entries are unique because the target columns form a free family. -/
theorem generatorChange_spec (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hv : ∀ a, HolAt (v a) x) (hw : ∀ b, HolAt (w b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val)
    (hm : ∀ᶠ z in punct E x, S.Normal Q j N w z.val)
    (h : S.prolong P ≤ S.prolong Q) (B : Matrix (Fin e) (Fin d) (HolOs x)) :
    B = S.generatorChange i j v N x ↔ ∀ a, ∑ b, B b a •
      (show S.lattice x from S.liftVec j (w b) x) = S.liftVec i (v a) x := by
  have he (a : Fin d) : ∑ b, S.generatorChange i j v N x b a •
      (show S.lattice x from S.liftVec j (w b) x) = S.liftVec i (v a) x := by
    let c := (S.coords j x).symm (S.liftVec i (v a) x)
    have hc : S.coords j x c = S.liftVec i (v a) x := (S.coords j x).apply_symm_apply _
    have hu : S.coords j x c ∈ S.prolong Q x := by
      rw [hc]
      apply ModSh.Sub.le_def.mp h x
      apply (S.mem_prolong P (S.liftVec_val i hi (hv a)).symm).mpr
      filter_upwards [hn] with z hz using (hz.2 _).mpr (Submodule.subset_span (Set.mem_range_self a))
    exact (S.liftVec_expand Q j hj hw hm c hu).trans hc
  refine ⟨fun hB ↦ hB.symm ▸ he,fun hb ↦ ?_⟩
  ext b a
  exact Fintype.linearIndependent_iffₛ.mp (S.liftVec_independent Q j hj hw hm)
    (fun t ↦ B t a) (fun t ↦ S.generatorChange i j v N x t a) ((hb a).trans (he a).symm) b

/-- Compatibility with both composition of inclusions and changes of chart.
For three frames of the same step this is the cocycle law at the crossing. -/
theorem generatorChange_mul (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hl : x ∈ (S.chart l).U) (hv : ∀ a, HolAt (v a) x) (hw : ∀ b, HolAt (w b) x)
    (hu : ∀ c, HolAt (u c) x) (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val)
    (hm : ∀ᶠ z in punct E x, S.Normal Q j N w z.val)
    (hr : ∀ᶠ z in punct E x, S.Normal T l R u z.val)
    (h : S.prolong P ≤ S.prolong Q) (h' : S.prolong Q ≤ S.prolong T) :
    S.generatorChange j l w R x * S.generatorChange i j v N x = S.generatorChange i l v R x := by
  have he := (S.generatorChange_spec i j hi hj hv hw hn hm h _).mp rfl
  have he' := (S.generatorChange_spec j l hj hl hw hu hm hr h' _).mp rfl
  apply (S.generatorChange_spec i l hi hl hv hu hn hr (h.trans h') _).mpr
  intro a
  simp only [Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) (he a)
  rw [← he' b,Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm,mul_smul]

theorem generatorChange_self (hi : x ∈ (S.chart i).U) (hv : ∀ a, HolAt (v a) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val) : S.generatorChange i i v L x = 1 := by
  symm
  apply (S.generatorChange_spec i i hi hi hv hv hn hn le_rfl _).mpr
  intro a
  simp [Matrix.one_apply]

/-- For the same filtration step the two comparisons are mutual inverses
at every point of the overlap, including points of the divisor. -/
theorem generatorChange_inv (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hv : ∀ a, HolAt (v a) x) (hw : ∀ b, HolAt (w b) x)
    (hn : ∀ᶠ z in punct E x, S.Normal P i L v z.val)
    (hm : ∀ᶠ z in punct E x, S.Normal P j N w z.val) :
    S.generatorChange j i w L x * S.generatorChange i j v N x = 1 ∧
    S.generatorChange i j v N x * S.generatorChange j i w L x = 1 :=
  ⟨(S.generatorChange_mul i j i hi hj hi hv hw hv hn hm hn le_rfl le_rfl).trans
    (S.generatorChange_self i hi hv hn),
   (S.generatorChange_mul j i j hj hi hj hw hv hw hm hn hm le_rfl le_rfl).trans
    (S.generatorChange_self j hj hw hm)⟩

end GeneratorChange
end Higgs.Plucker.GeneralSNC.Descent.System

/-! ## Comparing genuine box markings, including different centres and axes -/
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    (m : r.BoxMarking h a φ A ρ s) (m' : r.BoxMarking h a ψ A' ρ' s')

/-- Use the full joint-character gauge; discarding just the scalar factors
need not preserve this subspace. -/
abbrev gauged (p : ℤ) := m.correctedStep
  (fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)) p

theorem mem_gauged {t : Cn n} (p : ℤ) (v : Cn k) :
    v ∈ m.gauged p t ↔ fullGauge m.commute m.character_unit A (logBranch A t) v ∈
      (m.q (logBranch A t)).fil p := by
  let g := fullGauge m.commute m.character_unit A (logBranch A t)
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (g.apply_symm_apply w).symm ▸ hw
  · intro hv; exact ⟨_,hv,g.symm_apply_apply _⟩

theorem gauged_anti (t : Cn n) : Antitone (fun p ↦ m.gauged p t) := by
  intro p q hpq v hv
  exact (m.mem_gauged p v).mpr ((m.q _).pos.anti hpq ((m.mem_gauged q v).mp hv))

theorem gauged_top (t : Cn n) {p : ℤ} (hp : p ≤ 0) : m.gauged p t = ⊤ := by
  refine top_unique fun v _ ↦ (m.mem_gauged p v).mpr ?_
  let B := m.q (logBranch A t)
  exact B.pos.anti hp (B.pos.top.symm.le Submodule.mem_top)

theorem gauged_bot (t : Cn n) {p : ℤ} (hp : 2 * width M < p) : m.gauged p t = ⊥ := by
  let B := m.q (logBranch A t)
  let g := fullGauge m.commute m.character_unit A (logBranch A t)
  have hB : B.fil p ≤ ⊥ := (B.pos.anti (show 2 * width M + 1 ≤ p by omega)).trans B.pos.bot.le
  refine bot_unique fun v hv ↦ (show v = 0 from g.injective ?_)
  exact (show g v = 0 from hB ((m.mem_gauged p v).mp hv)).trans (map_zero g).symm

theorem gauged_rank (p : ℤ) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    finrank ℂ (m.gauged p t) = m.rankAtCenter p := by
  let g := fullGauge m.commute m.character_unit A (logBranch A t)
  exact (g.symm.submoduleMap ((m.q (logBranch A t)).fil p)).finrank_eq.symm.trans (m.rank_eq ht p)

/-- The lifted log parameters, the centres, and even the dimensions of the
source charts can differ. Equality is required only in the anchored fibre. -/
theorem gauged_compare {t : Cn n} {w : Cn d} (ht : t ∈ sncBox A ρ)
    (hw : w ∈ sncBox A' ρ') (he : φ t = ψ w) {u v : Cn k}
    (hc : m.generalFrame t u = m'.generalFrame w v) (p : ℤ) :
    u ∈ m.gauged p t ↔ v ∈ m'.gauged p w := by
  have hz := logBranch_mem ht
  have hz' := logBranch_mem hw
  have hp : r.v (m.σ (logBranch A t)) = r.v (m'.σ (logBranch A' w)) := by
    rw [m.proj _ hz,m'.proj _ hz',logProjection_branch ht,logProjection_branch hw,he]
  rw [m.mem_gauged,m'.mem_gauged,m.fil _ hz,m'.fil _ hz']
  exact r.marked_step_iff_of_coord h a hp hc p

/-- The rank bound chooses the projection rows. Interpolation off the axes
and removal produce *jointly* holomorphic columns at the crossing. -/
theorem gauged_columns (p : ℤ)
    (hd : finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (m.gauged p)) ≤ m.rankAtCenter p) :
    ∃ (R : Cn k →ₗ[ℂ] Cn (m.rankAtCenter p)) (u : Cn n → Fin (m.rankAtCenter p) → Cn k),
      AnalyticAt ℂ u 0 ∧ LinearIndependent ℂ (u 0) ∧
      (∀ b, R (u 0 b) = Pi.basisFun ℂ _ b) ∧
      ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), (∀ b, R (u t b) = Pi.basisFun ℂ _ b) ∧
        LinearIndependent ℂ (u t) ∧ Submodule.span ℂ (Set.range (u t)) = m.gauged p t := by
  have hv : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), HasColumns (m.gauged p) (m.rankAtCenter p) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using m.hasColumns_fullGauge p ht
  rw [snc_nhds_eq_regular A (m.hs.trans m.hsρ)] at hv hd ⊢
  obtain ⟨a,ha⟩ := exists_readout _ hd
  obtain ⟨C,_,hc⟩ := uniform_inverse _ ha
  exact ⟨readout a _,germs_of_subpole _ hv (ε := 0) (C := C) zero_lt_one
    (by simpa only [neg_zero,Real.rpow_zero,mul_one] using hc)⟩

/-- When the centre is in the open box, interpolation there already
provides the limiting rank. No estimate on inverse minors is needed. -/
theorem gauged_limit_of_mem (p : ℤ) (ht : (0 : Cn n) ∈ sncBox A ρ) :
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  rw [nhdsWithin_eq_nhds.mpr ((sncBox_open A).mem_nhds ht)]
  obtain ⟨a,hi⟩ := exists_readout _ (m.gauged_rank p ht).le
  let L := readout a (m.rankAtCenter p)
  have hc : HasColumns (m.gauged p) (m.rankAtCenter p) 0 := m.hasColumns_fullGauge p ht
  choose v hv he using fun b ↦ hc.interpolate L hi (Pi.basisFun ℂ _ b)
  let u := fun t b ↦ v b t
  have hli (t : Cn n) (h : ∀ b, L (u t b) = Pi.basisFun ℂ _ b) :
      LinearIndependent ℂ (u t) := by
    apply LinearIndependent.of_comp L
    rw [show L ∘ u t = ⇑(Pi.basisFun ℂ _) from funext h]
    exact (Pi.basisFun ℂ _).linearIndependent
  have hu : ContinuousAt u 0 := continuousAt_pi.mpr fun b ↦ (hv b).continuousAt
  have hn : ∀ᶠ t in 𝓝 (0 : Cn n), (∀ b, L (u t b) = Pi.basisFun ℂ _ b) ∧
      Submodule.span ℂ (Set.range (u t)) = m.gauged p t := by
    filter_upwards [eventually_all.mpr he,(sncBox_open A).mem_nhds ht] with t ht' ht''
    have hr : ∀ b, L (u t b) = Pi.basisFun ℂ _ b := fun b ↦ (ht' b).2
    refine ⟨hr,Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (ht' i).1)) ?_⟩
    rw [finrank_span_eq_card (hli t hr),Fintype.card_fin,m.gauged_rank p ht'']
  rw [limitSpan_eq_of_normalized (E := m.gauged p) L hu.tendsto hn,
    finrank_span_eq_card (hli 0 hn.self_of_nhds.1),Fintype.card_fin]

end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x y z : D.Z.ratPt}
    (I : r.GeneralChart h a D x) (K : r.GeneralChart h a D y)

/-- The punctured filtration expressed in the fixed copy of the anchored
fibre used by `generalWeightBundle`. -/
def anchoredStep (p : ℤ) (z : D.Z.ratPt) : Submodule ℂ (Cn k) :=
  (I.m.gauged p (I.t z)).comap (I.patch.basis z).symm.toLinearMap

omit [IsOpenImmersion j.hom] in
theorem basis_mem_anchored (p : ℤ) (z : D.Z.ratPt) (v : Cn k) :
    I.patch.basis z v ∈ I.anchoredStep p z ↔ v ∈ I.m.gauged p (I.t z) := by
  simp only [anchoredStep,Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

omit [IsOpenImmersion j.hom] in
theorem anchored_compare (p : ℤ) (hi : z ∈ I.C.patch) (hk : z ∈ K.C.patch)
    (hz : z.val.support ∉ (Set.range D.w.hom)ᶜ) : I.anchoredStep p z = K.anchoredStep p z := by
  obtain ⟨ht,he⟩ := I.at_off hi hz
  have hw := (K.at_off hk hz).1
  have hp : I.plot (I.t z) = K.plot (K.t z) := by
    let u := crossingOpen D I.ι I.C (I.t z)
    have he' : D.w.pt u = z := he
    have h₁ := I.on_open u (by rw [he']; exact hi)
    have h₂ := K.on_open u (by rw [he']; exact hk)
    rw [he'] at h₁ h₂; exact h₁.trans h₂.symm
  apply Submodule.ext
  intro v
  simp only [anchoredStep,Submodule.mem_comap,LinearEquiv.coe_coe]
  apply I.m.gauged_compare K.m ht hw hp _ p
  simp only [patch,LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

omit [IsOpenImmersion j.hom] in
theorem punct_tendsto : Tendsto (fun z : Off (Set.range D.w.hom)ᶜ ↦ I.t z.val)
    (punct (Set.range D.w.hom)ᶜ x) (𝓝[I.box] 0) := by
  have hc := crossing_coord D I.ι I.C
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto I.t (𝓝 x) (𝓝 (I.t x)) := (hc.2.1 I.C.mem_patch).continuousAt
    rw [show I.t x = 0 from hc.1] at ht
    exact ht.comp (punct_nhds _ _)
  · filter_upwards [punct_mem _ (I.C.open_patch.mem_nhds I.C.mem_patch)] with z hz using
      (I.at_off hz z.property).1

/-- The numerical condition concerns the fully corrected subspace, along
all joint approaches to the axes. -/
def RankBound (p : ℤ) : Prop :=
  finrank ℂ (limitSpan (𝓝[I.box] 0) (I.m.gauged p)) ≤ I.m.rankAtCenter p

omit [IsOpenImmersion j.hom] in
theorem rankBound_off (p : ℤ) (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ) : I.RankBound p := by
  have ht := (I.at_off I.C.mem_patch hx).1
  rw [show I.t x = 0 from (crossing_coord D I.ι I.C).1] at ht
  exact (I.m.gauged_limit_of_mem p ht).le

omit [IsOpenImmersion j.hom] in
theorem rankBound_of_proper (p : ℤ) (hd : 0 < I.m.rankAtCenter p →
    I.m.rankAtCenter p < k → I.RankBound p) : I.RankBound p := by
  by_cases h0 : I.m.rankAtCenter p = 0
  · have he : ∀ᶠ t in 𝓝[I.box] 0, I.m.gauged p t = ⊥ := by
      filter_upwards [self_mem_nhdsWithin] with t ht using
        Submodule.finrank_eq_zero.mp ((I.m.gauged_rank p ht).trans h0)
    unfold RankBound
    rw [limitSpan_eq_bot_of_eventually he]; simp
  by_cases hf : I.m.rankAtCenter p < k
  · exact hd (Nat.pos_of_ne_zero h0) hf
  unfold RankBound
  exact (Submodule.finrank_le _).trans (by simpa [Cn] using le_of_not_gt hf)

omit [IsOpenImmersion j.hom] in
theorem rankBound_of_subpole (p : ℤ) (hp : p ∈ (r.markedModel h a I.m.u).steps)
    (hs : I.m.SubpoleReadouts (fun t ↦ fullGauge I.m.commute I.m.character_unit
      (normalAxes I.n I.C.dim) (logBranch (normalAxes I.n I.C.dim) t))) : I.RankBound p :=
  I.m.limitRank_fullGauge_of_subpole hs p hp

set_option maxHeartbeats 2400000 in
omit [IsOpenImmersion j.hom] in
theorem normal_columns (p : ℤ) (hd : I.RankBound p) :
    ∃ (R : Cn k →ₗ[ℂ] Cn (I.m.rankAtCenter p))
      (v : Fin (I.m.rankAtCenter p) → D.Z.ratPt → Cn k),
      (∀ b, HolAt (v b) x) ∧ LinearIndependent ℂ (fun b ↦ v b x) ∧
      (∀ b, R (v b x) = Pi.basisFun ℂ _ b) ∧
      ∀ᶠ z in punct (Set.range D.w.hom)ᶜ x, (∀ b, R (v b z.val) = Pi.basisFun ℂ _ b) ∧
        Submodule.span ℂ (Set.range (fun b ↦ v b z.val)) = I.m.gauged p (I.t z.val) := by
  unfold RankBound at hd
  refine (I.m.gauged_columns p hd).elim fun R hR ↦ hR.elim fun u hu ↦ ?_
  let v := fun b y ↦ u (I.t y) b
  have hc := crossing_coord D I.ι I.C
  have hx : I.t x = 0 := hc.1
  refine ⟨R,v,fun b ↦ ?_,?_,?_,?_⟩
  · have ha : AnalyticAt ℂ (fun t ↦ u t b) (I.t x) := by
      rw [hx]; exact analyticAt_pi_iff.mp hu.1 b
    exact (holAt_of_analyticAt ha).comp (hc.2.1 I.C.mem_patch)
  · exact (congrArg (fun t ↦ LinearIndependent ℂ (u t)) hx).mpr hu.2.1
  · exact fun b ↦ (congrArg (fun t ↦ R (u t b)) hx).trans (hu.2.2.1 b)
  exact (I.punct_tendsto.eventually hu.2.2.2).mono fun _ hz ↦ ⟨hz.1,hz.2.2⟩

end GeneralChart

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D

/-- This whole family is used only on the open sheet. Its arbitrarily defined
boundary values are never queried in the definition of the sheaf. -/
def generalFibreStep (p : ℤ) (z : D.Z.ratPt) : Submodule ℂ (Cn k₀) :=
  (I₀ z).anchoredStep p z

/-- The zero-weight extension of the effective filtration as genuine analytic
subsheaves. No limiting filtration or projection is assumed. -/
def generalFlag (p : ℤ) : (r.generalWeightBundle h D).Sub :=
  (𝒜).prolong (r.generalFibreStep h D p)

theorem generalFlag_antitone : Antitone (r.generalFlag h D) := by
  intro p q hpq
  refine (𝒜).prolong_mono _ (Q := r.generalFibreStep h D p) fun z _ ↦ ?_
  exact Submodule.comap_mono ((I₀ z).m.gauged_anti ((I₀ z).t z) hpq)

/-- The prolonged filtration is exhaustive and separated even without a
limiting rank hypothesis at the crossing. -/
theorem generalFlag_top {p : ℤ} (hp : p ≤ 0) : r.generalFlag h D p = ⊤ := by
  refine (𝒜).prolong_eq_top (r.generalFibreStep h D p) fun z _ ↦ ?_
  exact top_unique fun v _ ↦ ((I₀ z).m.gauged_top ((I₀ z).t z) hp).symm.le Submodule.mem_top

theorem generalFlag_bot {p : ℤ} (hp : 2 * width M < p) : r.generalFlag h D p = ⊥ := by
  refine (𝒜).prolong_eq_bot (r.generalFibreStep h D p) fun z _ ↦ ?_
  let e := ((I₀ z).patch.basis z).symm
  refine bot_unique fun v hv ↦ (show v = 0 from e.injective ?_)
  have he : e v ∈ (I₀ z).m.gauged p ((I₀ z).t z) := hv
  exact (show e v = 0 from ((I₀ z).m.gauged_bot _ hp).le he).trans (map_zero e).symm

/-- Compare with *any* of the charts of the resolved atlas. -/
theorem generalFibreStep_iff (i : D.Z.ratPt) {z : D.Z.ratPt} (hi : z ∈ (I₀ i).C.patch)
    (hz : z.val.support ∉ Δ) (p : ℤ) (w : Cn k₀) :
    (I₀ i).patch.basis z w ∈ r.generalFibreStep h D p z ↔ w ∈ (I₀ i).m.gauged p ((I₀ i).t z) := by
  rw [generalFibreStep,← (I₀ i).anchored_compare (I₀ z) p hi (I₀ z).C.mem_patch hz]
  exact (I₀ i).basis_mem_anchored p z w

theorem generalFlag_coords (p : ℤ) (i : D.Z.ratPt) {z : D.Z.ratPt} (hi : z ∈ (I₀ i).C.patch)
    (u : Fin k₀ → HolOs z) :
    (𝒜).coords i z u ∈ r.generalFlag h D p z ↔
      ∀ᶠ w in punct Δ z, repVec u w.val ∈ (I₀ i).m.gauged p ((I₀ i).t w.val) := by
  refine ((𝒜).coords_mem (r.generalFibreStep h D p) i hi u).trans ?_
  apply eventually_congr
  filter_upwards [punct_mem _ ((I₀ i).C.open_patch.mem_nhds hi)] with w hw using
    r.generalFibreStep_iff h D i hw w.property p _

/-- In particular the actual canonical change of the total lattice respects
all filtration steps at all overlap stalks, not just the open fibres. -/
theorem generalChange_filtered (p : ℤ) (i j : D.Z.ratPt) {z : D.Z.ratPt}
    (hi : z ∈ (I₀ i).C.patch) (hj : z ∈ (I₀ j).C.patch) (u : System.model D.Z k₀ z) :
    (∀ᶠ w in punct Δ z, repVec (fun a ↦ (𝒜).change i j z u a) w.val ∈
      (I₀ j).m.gauged p ((I₀ j).t w.val)) ↔
    (∀ᶠ w in punct Δ z, repVec (fun a ↦ u a) w.val ∈ (I₀ i).m.gauged p ((I₀ i).t w.val)) := by
  exact (r.generalFlag_coords h D p j hj (fun a ↦ (𝒜).change i j z u a)).symm.trans
    (((𝒜).change_mem_prolong (r.generalFibreStep h D p) i j u).trans
      (r.generalFlag_coords h D p i hi (fun a ↦ u a)))

/-- Pull the normalized, jointly extended columns back to the resolved
sheet. The rows at the crossing are the very same as on the complement. -/
theorem generalFlag_normal (p : ℤ) (x : D.Z.ratPt) (hd : (I₀ x).RankBound p) :
    ∃ (R : Cn k₀ →ₗ[ℂ] Cn ((I₀ x).m.rankAtCenter p))
      (v : Fin ((I₀ x).m.rankAtCenter p) → D.Z.ratPt → Cn k₀),
      (∀ b, HolAt (v b) x) ∧ LinearIndependent ℂ (fun b ↦ v b x) ∧
      (∀ b, R (v b x) = Pi.basisFun ℂ _ b) ∧
      ∀ᶠ z in punct Δ x, (𝒜).Normal (r.generalFibreStep h D p) x R v z.val := by
  refine ((I₀ x).normal_columns p hd).elim fun R hR ↦ hR.elim fun v hv ↦ ?_
  refine ⟨R,v,hv.1,hv.2.1,hv.2.2.1,?_⟩
  filter_upwards [hv.2.2.2,punct_mem _ ((I₀ x).C.open_patch.mem_nhds (I₀ x).C.mem_patch)] with z hz hz'
  refine ⟨hz.1,fun w ↦ (r.generalFibreStep_iff h D x hz' z.property p w).trans ?_⟩
  exact iff_of_eq (congrArg (fun Q : Submodule ℂ (Cn k₀) ↦ w ∈ Q) hz.2.symm)

theorem generalFlag_freeAt (p : ℤ) (x : D.Z.ratPt) (hd : (I₀ x).RankBound p) :
    (r.generalFlag h D p).mod.FreeAt x (Fin ((I₀ x).m.rankAtCenter p)) := by
  exact (r.generalFlag_normal h D p x hd).elim fun _ hR ↦ hR.elim fun _ hv ↦
    (𝒜).freeAt_of_normal (r.generalFibreStep h D p) x (I₀ x).C.mem_patch hv.1 hv.2.2.2

/-- All indices are locally free on the original open locus. -/
theorem generalFlag_freeAt_off (p : ℤ) (x : D.Z.ratPt) (hx : x.val.support ∉ Δ) :
    (r.generalFlag h D p).mod.FreeAt x (Fin ((I₀ x).m.rankAtCenter p)) :=
  r.generalFlag_freeAt h D p x ((I₀ x).rankBound_off p hx)

/-- Only nonzero proper ranks on the divisor remain to be tested. -/
theorem generalFlag_vb (p : ℤ) (hd : ∀ x : D.Z.ratPt, x.val.support ∈ Δ →
    0 < (I₀ x).m.rankAtCenter p → (I₀ x).m.rankAtCenter p < k₀ → (I₀ x).RankBound p) :
    (r.generalFlag h D p).mod.VB := by
  intro x
  apply ModSh.FreeAt.vbAt (ι := Fin ((I₀ x).m.rankAtCenter p))
  by_cases hx : x.val.support ∈ Δ
  · exact r.generalFlag_freeAt h D p x ((I₀ x).rankBound_of_proper p (hd x hx))
  · exact r.generalFlag_freeAt_off h D p x hx

/-- On any open of the sheet the corrected coordinates of the given
representative must have zero weight at every centre. For the filtration
it suffices to check *pointwise* incidence away from the divisor. -/
theorem generalFlagSection_iff (p : ℤ) (W : TopologicalSpace.Opens D.Z.ratPt) (v : D.Z.ratPt → E₀) :
    (∃! s : (r.generalFlag h D p).mod.Sec W, ∀ y, ∀ hy : y ∈ W,
      (show (𝒜).lattice y from (s y ⟨hy⟩).val).val =
        germAt Δ y (fun w ↦ (finBasis ℂ E₀).equivFun (v w))) ↔
    ∀ y ∈ W, let I := I₀ y
      WeightNear I.patch.metric y (fun z ↦ (I.m.generalFrame (I.t z.val.val)).symm (v z.val.val)) ∧
      (y.val.support ∉ Δ → (I.m.generalFrame (I.t y)).symm (v y) ∈ I.m.gauged p (I.t y)) := by
  refine ((𝒜).prolong_section_pointwise (r.generalFibreStep h D p) W
    (fun w ↦ (finBasis ℂ E₀).equivFun (v w))).trans ?_
  refine forall_congr' fun y ↦ forall_congr' fun _ ↦ and_congr
    (r.generalWeight_iff h D (I₀ y) (I₀ y).C.mem_patch v) ?_
  apply forall_congr'
  intro _
  simp only [generalFibreStep,GeneralChart.anchoredStep,Submodule.mem_comap,LinearEquiv.coe_coe,
    GeneralChart.patch,LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.prolong
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.liftVec_expand
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.bases_of_normal
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.prolong_section_pointwise
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_punct
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_reg
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_spec
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_mul
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_self
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.generatorChange_inv
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.gauged_compare
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.gauged_columns
#print axioms Positive.Active.SelectedFrame.Restriction.GeneralChart.anchored_compare
#print axioms Positive.Active.SelectedFrame.Restriction.GeneralChart.rankBound_of_subpole
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_antitone
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_top
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_bot
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_coords
#print axioms Positive.Active.SelectedFrame.Restriction.generalChange_filtered
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_normal
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_freeAt
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_freeAt_off
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlag_vb
#print axioms Positive.Active.SelectedFrame.Restriction.generalFlagSection_iff
