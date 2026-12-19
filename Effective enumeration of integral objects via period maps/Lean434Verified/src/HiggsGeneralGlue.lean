import HiggsGeneralSNC

/-! # §4.3. The analytic bundle of zero weight on the resolved sheet

Compare both corrected frames in the same anchored fibre on the open sheet.
The ambient space for descent consists of *punctured germs*, not tuples of
boundary values. Membership in the resulting lattice is independent of the
chart; its regular sections are the locally represented families of germs.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.GeneralSNC
namespace Descent
variable {Y : SchFT ℂ} {E : Set Y.X} {k : ℕ} {x : Y.ratPt}

/-- A common target for all charts, using one fixed linear identification of
 the anchored fibre. No regularity or growth is imposed on the ambient germs. -/
abbrev Ambient (E : Set Y.X) (k : ℕ) (x : Y.ratPt) :=
  Germ (punctOn E x Set.univ) (Cn k)

def germAt (E : Set Y.X) (x : Y.ratPt) (v : Y.ratPt → Cn k) : Ambient E k x :=
  ↑(fun p : OffOn E Set.univ ↦ v p.val.val)

theorem germ_eq {v w : Y.ratPt → Cn k} : germAt E x v = germAt E x w ↔
    ∀ᶠ p in punct E x, v p.val = w p.val := by
  rw [germAt,germAt,Germ.coe_eq]
  simp only [EventuallyEq,punctOn,eventually_comap]
  exact ⟨fun h ↦ h.mono fun p hp ↦ hp ⟨p,Set.mem_univ _⟩ rfl,
    fun h ↦ h.mono fun _ hp p he ↦ he ▸ hp⟩

theorem germ_eq_near {v w : Y.ratPt → Cn k} (h : germAt E x v = germAt E x w) :
    ∀ᶠ y in 𝓝 x, germAt E y v = germAt E y w := by
  simp only [germ_eq,punct,away,eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

def repVec (u : Fin k → HolOs x) (y : Y.ratPt) : Cn k := fun i ↦ (u i).rep y

theorem hol_repVec (u : Fin k → HolOs x) : HolAt (repVec u) x :=
  regAt_pi.mpr fun i ↦ (u i).holAt_rep

theorem repVec_germ {v : Y.ratPt → Cn k} (hv : HolAt v x) :
    repVec (fun i ↦ holGerm x (fun z ↦ v z i)) =ᶠ[𝓝 x] v := by
  have h (i : Fin k) := (holGerm_eq_iff (holGerm x (fun z ↦ v z i)).holAt_rep
    (regAt_pi.mp hv i)).mp (HolOs.holGerm_rep _)
  filter_upwards [eventually_all.mpr h] with y hy using funext hy

/-- Local data extracted below from a general log-box marking. Neither a change
of frames nor any extension of such a change is a field of a patch. -/
structure Patch (E : Set Y.X) (k : ℕ) where
  U : Set Y.ratPt
  op : IsOpen U
  basis : Y.ratPt → Cn k ≃ₗ[ℂ] Cn k
  meter : Y.ratPt → Cn k →ₗ[ℂ] EuclideanSpace ℂ (Fin k)
  cols : ∀ i, ZeroWeight (fun p : OffOn E U ↦ meter p.val.val) (flatColumn i)
  free : ∀ y, ∀ hy : y ∈ U,
    Function.Bijective (weightMap (fun i ↦ (cols i).near (op.mem_nhds hy)))

namespace Patch
variable (A B : Patch E k)

abbrev metric (p : OffOn E A.U) := A.meter p.val.val

def read (x : Y.ratPt) : (Fin k → HolOs x) →ₗ[HolOs x] Ambient E k x where
  toFun u := germAt E x (fun z ↦ A.basis z (repVec u z))
  map_add' u v := by
    refine Eq.trans ?_ (Germ.coe_add (fun p : OffOn E Set.univ ↦ A.basis p.val.val
      (repVec u p.val.val)) (fun p ↦ A.basis p.val.val (repVec v p.val.val)))
    apply Germ.coe_eq.mpr
    have h (i : Fin k) : (u i + v i).rep =ᶠ[𝓝 x] fun y ↦ (u i).rep y + (v i).rep y := by
      apply (holGerm_eq_iff (HolOs.holAt_rep _) ((u i).holAt_rep.add (v i).holAt_rep)).mp
      rw [holGerm_add (u i).holAt_rep (v i).holAt_rep]; simp
    filter_upwards [((punct_nhds E x).comp (punctOn_val E x Set.univ)).eventually
      (eventually_all.mpr h)] with p hp
    change A.basis _ _ = A.basis _ _ + A.basis _ _
    rw [← map_add]; exact congrArg _ (funext hp)
  map_smul' a u := by
    refine Eq.trans ?_ (Germ.coe_smul' (fun p : OffOn E Set.univ ↦ a.rep p.val.val)
      (fun p ↦ A.basis p.val.val (repVec u p.val.val)))
    apply Germ.coe_eq.mpr
    have h (i : Fin k) : (a * u i).rep =ᶠ[𝓝 x] fun y ↦ a.rep y * (u i).rep y := by
      apply (holGerm_eq_iff (HolOs.holAt_rep _) (a.holAt_rep.mul (u i).holAt_rep)).mp
      rw [holGerm_mul a.holAt_rep (u i).holAt_rep]; simp
    filter_upwards [((punct_nhds E x).comp (punctOn_val E x Set.univ)).eventually
      (eventually_all.mpr h)] with p hp
    change A.basis _ _ = a.rep _ • A.basis _ _
    rw [← map_smul]; exact congrArg _ (funext hp)

theorem read_apply (u : Fin k → HolOs x) :
    A.read x u = germAt E x (fun z ↦ A.basis z (repVec u z)) := rfl

theorem read_inj (hE : SNC Y.π E) (x : Y.ratPt) : Function.Injective (A.read x) := by
  intro u v h
  funext i
  apply punctureHom_injective hE isOpen_univ (Set.mem_univ x)
  apply Germ.coe_eq.mpr
  filter_upwards [Germ.coe_eq.mp h] with p hp
  exact congrFun ((A.basis p.val.val).injective hp) i

/-- Intrinsic criterion on a section written in the common fibre. -/
theorem mem_range (hx : x ∈ A.U) (v : Y.ratPt → Cn k) :
    germAt E x v ∈ LinearMap.range (A.read x) ↔
      WeightNear A.metric x (fun p ↦ (A.basis p.val.val).symm (v p.val.val)) := by
  have hw (i) := (A.cols i).near (A.op.mem_nhds hx)
  rw [weightNear_iff_unique_flat hw (A.free _ hx)]
  have eq (u : Fin k → HolOs x) : A.read x u = germAt E x v ↔
      ∀ᶠ p in punctOn E x A.U, repVec u p.val.val = (A.basis p.val.val).symm (v p.val.val) := by
    change germAt E x (fun z ↦ A.basis z (repVec u z)) = germAt E x v ↔ _
    rw [germ_eq]
    constructor
    · intro h
      filter_upwards [(punctOn_val E x A.U).eventually h] with p hp
      exact (LinearEquiv.eq_symm_apply _).mpr hp
    · intro h
      filter_upwards [punct_mem E (A.op.mem_nhds hx),eventually_comap.mp h] with p hp he
      exact (LinearEquiv.eq_symm_apply _).mp (he ⟨p,hp⟩ rfl)
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,(eq u).mp hu,fun w hw' ↦ ?_⟩
    apply (A.free x hx).1
    apply Subtype.ext
    rw [flat_weightMap_apply,flat_weightMap_apply]
    exact Germ.coe_eq.mpr (hw'.and ((eq u).mp hu) |>.mono fun p hp ↦ hp.1.trans hp.2.symm)
  · rintro ⟨u,hu,_⟩; exact ⟨u,(eq u).mpr hu⟩

/-- Only on the complement: an isometry and holomorphic change. -/
def Compares : Prop := ∀ z ∈ A.U, z ∈ B.U → z.val.support ∉ E →
  (∀ v, ‖B.meter z ((B.basis z).symm (A.basis z v))‖ = ‖A.meter z v‖) ∧
  ∀ g : Y.ratPt → Cn k, HolAt g z →
    HolAt (fun w ↦ (B.basis w).symm (A.basis w (g w))) z

/-- Transfer every nearby slow estimate using the same equation on the two
sides. The comparison itself has no boundary regularity hypothesis. -/
theorem range_le (hab : A.Compares B) (ha : x ∈ A.U) (hb : x ∈ B.U) :
    LinearMap.range (A.read x) ≤ LinearMap.range (B.read x) := by
  rintro _ ⟨u,rfl⟩
  let g := repVec u
  have hs : WeightNear A.metric x (fun p ↦ g p.val.val) := by
    have ht := (A.mem_range ha (fun z ↦ A.basis z (g z))).mp ⟨u,rfl⟩
    simpa only [LinearEquiv.symm_apply_apply] using ht
  apply (B.mem_range hb (fun z ↦ A.basis z (g z))).mpr
  constructor
  · have ht := (punct_nhds E x).comp (punctOn_val E x B.U)
    filter_upwards [ht.eventually (A.op.mem_nhds ha),ht.eventually (hol_repVec u).eventually]
      with p hp hgp i
    exact (regAt_pi.mp ((hab _ hp p.property p.val.property).2 g hgp) i).comp (hol_val_val p)
  · filter_upwards [hs.2,A.op.mem_nhds ha,B.op.mem_nhds hb] with z hz hza hzb a
    have he := (Slow.off_restrict_iff a (A.op.mem_nhds hza)
      (fun p ↦ ‖A.meter p.val (g p.val)‖)).mpr (hz a)
    apply ((Slow.off_restrict_iff a (B.op.mem_nhds hzb) _).mp he).mono
    filter_upwards [(punctOn_val E z B.U).eventually (punct_mem E (A.op.mem_nhds hza))]
      with p hp using ((hab _ hp p.property p.val.property).1 _).le

end Patch

/-- This intermediate object has comparison only off the boundary. In the
application even this comparison and the cover are constructed, not inputs. -/
structure System (E : Set Y.X) (k : ℕ) where
  snc : SNC Y.π E
  chart : Y.ratPt → Patch E k
  center : ∀ x, x ∈ (chart x).U
  compares : ∀ i j, (chart i).Compares (chart j)

namespace System
variable (S : System E k) (i j l : Y.ratPt)

/-- The zero-weight lattice, literally a submodule of the ambient germ module. -/
def lattice (x : Y.ratPt) : Submodule (HolOs x) (Ambient E k x) :=
  LinearMap.range ((S.chart x).read x)

theorem range_eq (hi : x ∈ (S.chart i).U) :
    LinearMap.range ((S.chart i).read x) = S.lattice x :=
  le_antisymm ((S.chart i).range_le _ (S.compares i x) hi (S.center x))
    ((S.chart x).range_le _ (S.compares x i) (S.center x) hi)

theorem lattice_iff (hi : x ∈ (S.chart i).U) (v : Y.ratPt → Cn k) :
    germAt E x v ∈ S.lattice x ↔ WeightNear (S.chart i).metric x
      (fun p ↦ ((S.chart i).basis p.val.val).symm (v p.val.val)) := by
  rw [← S.range_eq i hi]; exact (S.chart i).mem_range hi v

/-- Genuine frame on its patch; outside it the total family of stalk maps
uses the centre's own chart, with no assertion of regularity there. -/
def coords (i x : Y.ratPt) : (Fin k → HolOs x) ≃ₗ[HolOs x] S.lattice x :=
  if hi : x ∈ (S.chart i).U then
    (LinearEquiv.ofInjective _ ((S.chart i).read_inj S.snc x)).trans
      (LinearEquiv.ofEq _ _ (S.range_eq i hi))
  else LinearEquiv.ofInjective _ ((S.chart x).read_inj S.snc x)

theorem coords_val (hi : x ∈ (S.chart i).U) (u : Fin k → HolOs x) :
    (S.coords i x u).val = (S.chart i).read x u := by
  rw [coords,dite_eq_left hi]; rfl

/-- Each element of the lattice is induced by one section on a whole
punctured neighbourhood, simultaneously at all nearby centres. -/
theorem represented (u : S.lattice x) :
    ∃ v : Y.ratPt → Cn k, germAt E x v = u.val ∧ ∀ᶠ y in 𝓝 x, germAt E y v ∈ S.lattice y := by
  obtain ⟨a,ha⟩ := u.property
  refine ⟨fun z ↦ (S.chart x).basis z (repVec a z),ha,?_⟩
  filter_upwards [(S.chart x).op.mem_nhds (S.center x),(hol_repVec a).eventually] with y hy hv
  rw [← S.range_eq x hy]
  refine ⟨fun b ↦ holGerm y (fun z ↦ repVec a z b),?_⟩
  rw [Patch.read_apply,germ_eq]
  filter_upwards [(punct_nhds E y).eventually (repVec_germ hv)] with p hp
  exact congrArg ((S.chart x).basis p.val) hp

/-- A section is locally one representative on the complement, not just
an arbitrary choice at each point. Its values already lie in the lattice. -/
def Regular (x : Y.ratPt) (s : ∀ y, S.lattice y) : Prop :=
  ∃ v : Y.ratPt → Cn k, ∀ᶠ y in 𝓝 x, germAt E y v = (s y).val

def data : ModSh.GermData (HolSheaf Y.ratPt) (fun y ↦ ↥(S.lattice y)) where
  RegAt := S.Regular
  congr := by
    rintro x s t ⟨v,hv⟩ h
    exact ⟨v,(hv.and h).mono fun y hy ↦ hy.1.trans (congrArg Subtype.val hy.2)⟩
  eventually := by
    rintro x s ⟨v,hv⟩
    exact (eventually_eventually_nhds.mpr hv).mono fun _ h ↦ ⟨v,h⟩
  exists_regAt := by
    intro x u
    obtain ⟨v,hx,h⟩ := S.represented u
    let t (y : Y.ratPt) : S.lattice y :=
      if hy : germAt E y v ∈ S.lattice y then ⟨_,hy⟩ else 0
    have ht (y) (hy : germAt E y v ∈ S.lattice y) : germAt E y v = (t y).val := by
      simp only [t,dite_eq_left hy]
    exact ⟨t,⟨v,h.mono ht⟩,Subtype.ext ((ht x h.self_of_nhds).symm.trans hx)⟩
  local_eq := by
    rintro x s t ⟨v,hv⟩ ⟨w,hw⟩ he
    have h := germ_eq_near (hv.self_of_nhds.trans
      ((congrArg Subtype.val he).trans hw.self_of_nhds.symm))
    filter_upwards [hv,hw,h] with y hy hz he' using Subtype.ext (hy.symm.trans (he'.trans hz))
  zero := fun {_} ↦ ⟨0,Eventually.of_forall fun _ ↦ Germ.coe_zero⟩
  add := by
    rintro x s t ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨v+w,?_⟩
    filter_upwards [hv,hw] with y hy hz
    change germAt E y (v+w) = (s y).val + (t y).val
    rw [← hy,← hz]; exact Germ.coe_add _ _
  neg := by
    rintro x s ⟨v,hv⟩
    refine ⟨-v,?_⟩
    filter_upwards [hv] with y hy
    change germAt E y (-v) = -(s y).val
    rw [← hy]; exact Germ.coe_neg _
  smul := by
    rintro x a s ha ⟨v,hv⟩
    obtain ⟨f,hf,he⟩ := HolSheaf.regAt_iff.mp ha
    refine ⟨f • v,?_⟩
    filter_upwards [hf.eventually,he,hv] with y hy ha' hv'
    change germAt E y (f • v) = (show HolOs y from a y) • (s y).val
    rw [← ha',← hv']
    refine Eq.trans ?_ (Germ.coe_smul' (fun p : OffOn E Set.univ ↦ (holGerm y f).rep p.val.val)
      (fun p ↦ v p.val.val))
    apply Germ.coe_eq.mpr
    have h := (holGerm_eq_iff (holGerm y f).holAt_rep hy).mp (HolOs.holGerm_rep _)
    filter_upwards [((punct_nhds E y).comp (punctOn_val E y Set.univ)).eventually h] with p hp
    exact congrArg (· • v p.val.val) hp.symm

/-- The actual module sheaf over the analytic structure sheaf. -/
def bundle : ModSh (HolSheaf Y.ratPt) := S.data.modSh

abbrev model (Y : SchFT ℂ) (k : ℕ) := (HolSheaf Y.ratPt).free (Fin k)

def frame (i x : Y.ratPt) : model Y k x ≃ₗ[(HolSheaf Y.ratPt).stalk x] S.bundle.stalk x := by
  let e : (Fin k →₀ HolOs x) ≃ₗ[HolOs x] S.lattice x :=
    (Finsupp.linearEquivFunOnFinite (HolOs x) (HolOs x) (Fin k)).trans (S.coords i x)
  exact e

theorem frame_val (hi : x ∈ (S.chart i).U) (u : model Y k x) :
    (show S.lattice x from S.frame i x u).val = (S.chart i).read x (fun j ↦ u j) :=
  S.coords_val i hi (fun j ↦ u j)

theorem frame_reg : (model Y k).HomRegOn S.bundle (S.chart i).U
    (fun x ↦ (S.frame i x).toLinearMap) := by
  intro x hi s hs
  let v (z : Y.ratPt) : Cn k := fun b ↦ HolRing.value (s z b)
  have h (b : Fin k) := (RingSh.free_regAt_iff.mp hs).1 b
  apply S.data.regAt_modSh.mpr
  refine ⟨fun z ↦ (S.chart i).basis z (v z),?_⟩
  filter_upwards [(S.chart i).op.mem_nhds hi,eventually_all.mpr (fun b ↦ (h b).eventually)]
    with y hy hsy
  rw [LinearEquiv.coe_coe,S.frame_val i hy,Patch.read_apply,germ_eq]
  have he (b : Fin k) : (fun z ↦ v z b) =ᶠ[𝓝 y] (show HolOs y from s y b).rep := by
    obtain ⟨hv,hg⟩ := HolSheaf.regAt_values (hsy b)
    exact (holGerm_eq_iff hv (HolOs.holAt_rep _)).mp (hg.trans (HolOs.holGerm_rep _).symm)
  filter_upwards [(punct_nhds E y).eventually (eventually_all.mpr he)] with p hp
  exact congrArg ((S.chart i).basis p.val) (funext hp)

theorem frame_inv_reg : S.bundle.HomRegOn (model Y k) (S.chart i).U
    (fun x ↦ (S.frame i x).symm.toLinearMap) := (S.frame_reg i).symm

theorem vbOfRank : S.bundle.VBOfRank k := fun x ↦
  ⟨(S.chart x).U,(S.chart x).op.mem_nhds (S.center x),_,S.frame_reg x,
    fun y _ ↦ (S.frame x y).bijective⟩

theorem vb : S.bundle.VB := S.vbOfRank.vb

/-- Direction: source coordinates `i` to target coordinates `j`. -/
def change (i j x : Y.ratPt) : model Y k x ≃ₗ[(HolSheaf Y.ratPt).stalk x] model Y k x :=
  (S.frame i x).trans (S.frame j x).symm

theorem change_reg : (model Y k).HomRegOn (model Y k) ((S.chart i).U ∩ (S.chart j).U)
    (fun x ↦ (S.change i j x).toLinearMap) :=
  fun _ hx _ hs ↦ S.frame_inv_reg j hx.2 (S.frame_reg i hx.1 hs)

theorem cocycle (x : Y.ratPt) :
    (S.change i j x).trans (S.change j l x) = S.change i l x := by
  ext u; simp only [change,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem change_spec (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U) (u v : model Y k x) :
    S.change i j x u = v ↔
      (S.chart i).read x (fun b ↦ u b) = (S.chart j).read x (fun b ↦ v b) := by
  rw [← S.frame_val i hi,← S.frame_val j hj,Subtype.val_inj]
  exact (LinearEquiv.symm_apply_eq _).trans Iff.rfl

/-- The glued stalk identifies with Deng's actual zero-weight module, by
restriction of the coordinates of the corrected frame. -/
def weightEquiv (hi : x ∈ (S.chart i).U) :
    S.lattice x ≃ₗ[HolOs x] weightStalk (S.chart i).metric x :=
  (S.coords i x).symm.trans (flatWeightEquiv _ ((S.chart i).free x hi))

theorem weightEquiv_apply (hi : x ∈ (S.chart i).U) (u : S.lattice x) :
    (S.weightEquiv i hi u).val = ↑(fun p : OffOn E (S.chart i).U ↦
      repVec ((S.coords i x).symm u) p.val.val) :=
  flatWeightEquiv_apply _ ((S.chart i).free _ hi) ((S.coords i x).symm u)

/-- This identification is restriction of the *same punctured germ*, not just
an abstract isomorphism between free modules of the same rank. -/
theorem weightEquiv_germ (hi : x ∈ (S.chart i).U) (u : S.lattice x)
    (v : Y.ratPt → Cn k) (hv : germAt E x v = u.val) :
    (S.weightEquiv i hi u).val = ↑(fun p : OffOn E (S.chart i).U ↦
      ((S.chart i).basis p.val.val).symm (v p.val.val)) := by
  have he := S.coords_val i hi ((S.coords i x).symm u)
  rw [LinearEquiv.apply_symm_apply,Patch.read_apply,← hv,germ_eq] at he
  rw [S.weightEquiv_apply i hi]
  apply Germ.coe_eq.mpr
  filter_upwards [(punctOn_val E x (S.chart i).U).eventually he] with p hp
  exact (LinearEquiv.eq_symm_apply _).mpr hp.symm

section Sections
variable {W W' : TopologicalSpace.Opens Y.ratPt}

/-- Actual mutually inverse maps on sections over any subopen. -/
def frameSec (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U) :
    (model Y k).Sec W ≃ₗ[(HolSheaf Y.ratPt).Sec W] S.bundle.Sec W where
  __ := ((S.frame_reg i).mono hi).sec (U := W)
  invFun := ((S.frame_inv_reg i).mono hi).sec (U := W)
  left_inv _ := Sheets.Hom.ext (funext fun y ↦ funext fun _ ↦ (S.frame i y).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun y ↦ funext fun _ ↦ (S.frame i y).apply_symm_apply _)

theorem frameSec_apply (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U) (s : (model Y k).Sec W)
    (y : Y.ratPt) (hy : (TopSite Y.ratPt).ptOver W y) : S.frameSec i hi s y hy = S.frame i y (s y hy) := rfl

theorem frameSec_res (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U)
    (hi' : (W' : Set Y.ratPt) ⊆ (S.chart i).U) (f : W' ⟶ W) (s : (model Y k).Sec W) :
    S.bundle.res f (S.frameSec i hi s) = S.frameSec i hi' ((model Y k).res f s) := rfl

def changeSec (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U)
    (hj : (W : Set Y.ratPt) ⊆ (S.chart j).U) :
    (model Y k).Sec W ≃ₗ[(HolSheaf Y.ratPt).Sec W] (model Y k).Sec W :=
  (S.frameSec i hi).trans (S.frameSec j hj).symm

theorem changeSec_apply (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U)
    (hj : (W : Set Y.ratPt) ⊆ (S.chart j).U) (s : (model Y k).Sec W) (y : Y.ratPt) (hy : (TopSite Y.ratPt).ptOver W y) :
    S.changeSec i j hi hj s y hy = S.change i j y (s y hy) := rfl

theorem changeSec_res (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U)
    (hj : (W : Set Y.ratPt) ⊆ (S.chart j).U) (hi' : (W' : Set Y.ratPt) ⊆ (S.chart i).U)
    (hj' : (W' : Set Y.ratPt) ⊆ (S.chart j).U) (f : W' ⟶ W) (s : (model Y k).Sec W) :
    (model Y k).res f (S.changeSec i j hi hj s) =
      S.changeSec i j hi' hj' ((model Y k).res f s) := rfl

theorem changeSec_cocycle (hi : (W : Set Y.ratPt) ⊆ (S.chart i).U)
    (hj : (W : Set Y.ratPt) ⊆ (S.chart j).U) (hl : (W : Set Y.ratPt) ⊆ (S.chart l).U) :
    (S.changeSec i j hi hj).trans (S.changeSec j l hj hl) = S.changeSec i l hi hl := by
  apply LinearEquiv.ext
  intro s
  simp only [changeSec,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

/-- A single representative on the open part extends to a unique section on
`W` exactly when each punctured germ belongs to the lattice. No choice of
an extension, even locally, is an input here. -/
theorem section_iff (W : TopologicalSpace.Opens Y.ratPt) (v : Y.ratPt → Cn k) :
    (∃! s : S.bundle.Sec W, ∀ y, ∀ hy : y ∈ W,
      (show S.lattice y from s y ⟨hy⟩).val = germAt E y v) ↔
    ∀ y ∈ W, germAt E y v ∈ S.lattice y := by
  constructor
  · rintro ⟨s,hs,_⟩ y hy
    rw [← hs y hy]
    exact Subtype.property _
  · intro hv
    let t : S.bundle.Raw := fun y ↦ if hy : y ∈ W then (⟨_,hv y hy⟩ : S.lattice y) else 0
    have he (y) (hy : y ∈ W) : (show S.lattice y from t y).val = germAt E y v := by
      simp only [t,dite_eq_left hy]
    have ht : S.bundle.RegOn W t := by
      intro x hx
      apply S.data.regAt_modSh.mpr
      exact ⟨v,(W.isOpen.eventually_mem hx).mono fun y hy ↦ (he y hy).symm⟩
    refine ⟨S.bundle.sheets.mkSec _ ht.good,he,?_⟩
    intro s hs
    apply Sheets.Hom.ext
    funext y hy
    exact Subtype.ext ((hs y hy.down).trans (he y hy.down).symm)

end Sections

end System
end Descent
end Higgs.Plucker.GeneralSNC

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

/-- Transport works between *different* period domains. Only the index
interval of their graded pieces has to agree. -/
private theorem sq_overlap {N : Model V} {e : V ≃ₗ[ℂ] V} {Q : Flag M} {Q' : Flag N}
    (hs : N.steps = M.steps) (hc : Carries e Q Q')
    (hi : ∀ u v, N.h (e u) (e v) = M.h u v) (v : V) :
    hodgeSq Q' (e v) = hodgeSq Q v := by
  simp only [hodgeSq,hs,Flag.mass,hc.graded_projection hi,hi]

private theorem overlap_coord {x : P.O.ratPt} (y z : r.V) (hy : r.v y = x) (hz : r.v z = x) :
    r.recoordinate a y z = (a.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨y,hy⟩ ⟨z,hz⟩))).trans a.symm := by
  rw [r.frameChange_complex, recoordinate, markingToFibre, markingToFibre,
    r.coord_eq rfl hy, r.coord_eq rfl hz]
  rfl

private theorem marked_steps (u : r.V) :
    (r.markedModel h a u).steps = Finset.Icc 0 (2 * width M) := rfl

private theorem overlap_metric {x : P.O.ratPt} {y z u w : r.V}
    (hy : r.v y = x) (hz : r.v z = x)
    (hu : r.markedPairing b u = r.markedPairing b y)
    (hw : r.markedPairing b w = r.markedPairing b z)
    (Q : Flag (r.markedModel h a u)) (Q' : Flag (r.markedModel h a w))
    (hQ : Q.fil = r.markedFil h a y) (hQ' : Q'.fil = r.markedFil h a z) (v : E₀) :
    hodgeNorm Q' ((r.markingToFibre a z).symm v) =
      hodgeNorm Q ((r.markingToFibre a y).symm v) := by
  let e := r.recoordinate a y z
  have hd : e = _ := r.overlap_coord a y z hy hz
  have hm := r.frameChange_matches h ⟨y,hy⟩ ⟨z,hz⟩
  have hc : Carries e Q Q' := by
    intro j v
    rw [hQ',hQ,hd]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact hm.step j (a v)
  have hi (v v' : Cn k) : (r.markedModel h a w).h (e v) (e v') =
      (r.markedModel h a u).h v v' := by
    rw [r.markedModel_form,r.markedModel_form,hu,hw,hd]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hm.pair (a v) (a v')
  have hx := sq_overlap (Q := Q) (Q' := Q')
    ((r.marked_steps h a w).trans (r.marked_steps h a u).symm) hc hi ((r.markingToFibre a y).symm v)
  simp only [e,recoordinate,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at hx
  exact congrArg Real.sqrt hx

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    (m : r.BoxMarking h a φ A ρ s) (m' : r.BoxMarking h a ψ A' ρ' s')

private theorem log_pair {z : Cn n} (hz : z ∈ logBox A ρ) :
    r.markedPairing b m.u = r.markedPairing b (m.σ z) := by
  let U := logBox A ρ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  rw [← m.base]
  exact ((r.markedPairing_flat h).comp_continuous
    (continuousOn_iff_continuous_domRestrict.mp m.cont)).apply_eq_of_preconnectedSpace
      ⟨_,logCenter_mem A m.hs m.hsρ⟩ ⟨z,hz⟩

/-- Comparison of the two Hodge norms, not of auxiliary trivializing norms.
The starting polarization of each period domain is transported separately. -/
theorem meter_overlap {t : Cn n} {w : Cn d} (ht : t ∈ sncBox A ρ) (hw : w ∈ sncBox A' ρ')
    (he : φ t = ψ w) (x : E₀) : m'.meter w x = m.meter t x := by
  let z := logBranch A t
  let z' := logBranch A' w
  have hz : z ∈ logBox A ρ := logBranch_mem ht
  have hz' : z' ∈ logBox A' ρ' := logBranch_mem hw
  have h₁ : r.v (m.σ z) = φ t := (m.proj z hz).trans (congrArg φ (logProjection_branch ht))
  have h₂ : r.v (m'.σ z') = φ t :=
    (m'.proj z' hz').trans ((congrArg ψ (logProjection_branch hw)).trans he.symm)
  exact r.overlap_metric h a h₁ h₂ (m.log_pair hz) (m'.log_pair hz')
    (m.q z) (m'.q z') (m.fil z hz) (m'.fil z' hz') x

/-- Pull back a moving section by a holomorphic change of parameters. A
continuous lift for the first box is also a lift for the second, locally. -/
theorem analytic_overlap {w : Cn d} {p : Cn d → Cn n} (hw : w ∈ sncBox A' ρ')
    (hp : AnalyticAt ℂ p w) (ht : p w ∈ sncBox A ρ)
    (he : ∀ᶠ z in 𝓝 w, φ (p z) = ψ z) {v : Cn n → Cn k} (hv : AnalyticAt ℂ v (p w)) :
    AnalyticAt ℂ (fun z ↦ (m'.generalFrame z).symm (m.generalFrame (p z) (v (p z)))) w := by
  have hz : r.HolBoxSection a φ A ρ (fun _ ↦ 0) := by
    rw [m.generalHol_iff]; simp only [map_zero]; exact fun _ _ ↦ analyticAt_const
  obtain ⟨W,τ,hW,hτ,hvτ,_⟩ := hz _ ht
  let T := {z | p z ∈ W ∧ AnalyticAt ℂ p z ∧ φ (p z) = ψ z}
  have hT : T ∈ 𝓝 w := inter_mem (hp.continuousAt.preimage_mem_nhds hW)
    (inter_mem hp.eventually_analyticAt he)
  have hτ' : ContinuousOn (τ ∘ p) T := hτ.comp
    (fun _ hz ↦ hz.2.1.continuousAt.continuousWithinAt) (fun _ hz ↦ hz.1)
  have he' (z) (hz : z ∈ T) : r.v ((τ ∘ p) z) = ψ z := (hvτ _ hz.1).trans hz.2.2
  have ha := (m.generalFrame_analytic ht hW hτ hvτ hv).1.comp hp
  simpa only [Function.comp_def,LinearEquiv.apply_symm_apply] using
    (m'.generalFrame_analytic hw hT hτ' he' ha).2

end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

/-- Keep track of the actual crossing chart and the actual log covering lift.
There are no data on intersections in this type. -/
structure GeneralChart (x : D.Z.ratPt) where
  n : ℕ
  ι : Fin n ≃ Scheme.Hom.active x.val.support D.boundary.J
  C : CrossingChart D.w D.boundary.J x (fun i ↦ (ι i).val)
  s : ℝ
  m : r.BoxMarking h a (crossingPlot D ι C) (normalAxes n C.dim) C.radius s
  good : r.GeneralResolvedWeight h D ι C a m

namespace GeneralChart
variable {r h a D} {x y : D.Z.ratPt}
    (I : r.GeneralChart h a D x) (K : r.GeneralChart h a D y)

abbrev t := crossingCoord D I.ι I.C
abbrev point := crossingPoint D I.ι I.C
abbrev plot := crossingPlot D I.ι I.C
abbrev box := sncBox (normalAxes I.n I.C.dim) I.C.radius

/-- The auxiliary identification `a` is fixed across the entire sheet. -/
def patch : Descent.Patch (Set.range D.w.hom)ᶜ k where
  U := I.C.patch
  op := I.C.open_patch
  basis z := (I.m.generalFrame (I.t z)).trans a.symm
  meter z := generalMeter I.m.commute I.m.character_unit (normalAxes I.n I.C.dim) I.m.q (I.t z)
  cols := I.good.2.choose
  free z hz := (I.good.2.choose_spec.1 z hz).1

omit [IsOpenImmersion j.hom] in
theorem at_off {z : D.Z.ratPt} (hi : z ∈ I.C.patch) (hz : z.val.support ∉ (Set.range D.w.hom)ᶜ) :
    I.t z ∈ I.box ∧ D.w.pt (crossingOpen D I.ι I.C (I.t z)) = z := by
  have he := (I.good.1 ⟨⟨z,hz⟩,hi⟩).1
  change D.w.pt (crossingOpen D I.ι I.C (I.t z)) = z at he
  refine ⟨?_,he⟩
  have ht := (crossing_open_inv D I.ι I.C (he.symm ▸ hi :
    D.w.pt (crossingOpen D I.ι I.C (I.t z)) ∈ I.C.patch)).1
  rwa [he] at ht

omit [IsOpenImmersion j.hom] in
theorem on_open (u : D.C.ratPt) (hu : D.w.pt u ∈ I.C.patch) :
    I.plot (I.t (D.w.pt u)) = (D.v ≫ π).pt u :=
  ((crossing_coord D I.ι I.C).2.2.2.2.1 u hu).2

omit [IsOpenImmersion j.hom] in
theorem hol_change {z : D.Z.ratPt} (hi : z ∈ I.C.patch) (hk : z ∈ K.C.patch)
    (hz : z.val.support ∉ (Set.range D.w.hom)ᶜ) {g : D.Z.ratPt → Cn k} (hg : HolAt g z) :
    HolAt (fun w ↦ (K.m.generalFrame (K.t w)).symm (I.m.generalFrame (I.t w) (g w))) z := by
  let q := K.t z
  let p := I.t ∘ K.point
  let v := g ∘ I.point
  have hi' := crossing_coord D I.ι I.C
  have hk' := crossing_coord D K.ι K.C
  have hq : K.point q = z := crossing_inv D K.ι K.C hk
  have ht : HolAt K.point q := hk'.2.2.1 (hk'.2.2.2.1.mapsTo hk)
  have hu : K.point q ∈ I.C.patch := hq.symm ▸ hi
  have hp : HolAt p q := (hi'.2.1 hu).comp ht
  have hv : HolAt v (p q) := by
    have he : I.point (p q) = z := (crossing_inv D I.ι I.C hu).trans hq
    have hg' : HolAt g (I.point (p q)) := he.symm ▸ hg
    exact hg'.comp (hi'.2.2.1 (hi'.2.2.2.1.mapsTo hu))
  have hq' : q ∈ K.box := (K.at_off hk hz).1
  have hp' : p q ∈ I.box := by
    change I.t (K.point q) ∈ I.box
    rw [hq]; exact (I.at_off hi hz).1
  have he : ∀ᶠ w in 𝓝 q, I.plot (p w) = K.plot w := by
    filter_upwards [(sncBox_open _).mem_nhds hq',ht.continuousAt.preimage_mem_nhds
      (I.C.open_patch.mem_nhds hu)] with w hw hw'
    let u := crossingOpen D K.ι K.C w
    have eq : D.w.pt u = K.point w := hk'.2.2.2.2.2 _ hw
    change I.plot (I.t (K.point w)) = (D.v ≫ π).pt u
    rw [← eq]
    exact I.on_open u (by rw [eq]; exact hw')
  have ha := I.m.analytic_overlap K.m hq' hp.analyticAt hp' he hv.analyticAt
  apply ((holAt_of_analyticAt ha).comp (hk'.2.1 hk)).congr
  filter_upwards [I.C.open_patch.mem_nhds hi,K.C.open_patch.mem_nhds hk] with w hw hw'
  have he₁ : K.point (K.t w) = w := crossing_inv D K.ι K.C hw'
  have he₂ : I.point (I.t w) = w := crossing_inv D I.ι I.C hw
  simp only [Function.comp_apply,p,v,he₁,he₂]

omit [IsOpenImmersion j.hom] in
theorem compares : I.patch.Compares K.patch := by
  intro z hi hk hz
  obtain ⟨hi',he⟩ := I.at_off hi hz
  have hk' := (K.at_off hk hz).1
  have hp : I.plot (I.t z) = K.plot (K.t z) := by
    let u := crossingOpen D I.ι I.C (I.t z)
    have he' : D.w.pt u = z := he
    have h₁ := I.on_open u (by rw [he']; exact hi)
    have h₂ := K.on_open u (by rw [he']; exact hk)
    rw [he'] at h₁ h₂; exact h₁.trans h₂.symm
  constructor
  · intro v
    have ha := (I.good.1 ⟨⟨z,hz⟩,hi⟩).2 v
    have hb := (K.good.1 ⟨⟨z,hz⟩,hk⟩).2 ((K.patch.basis z).symm (I.patch.basis z v))
    refine hb.trans (Eq.trans ?_ ha.symm)
    simp only [patch,LinearEquiv.symm_trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
    exact I.m.meter_overlap K.m hi' hk' hp _
  · intro g hg
    simp only [patch,LinearEquiv.symm_trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
    exact I.hol_change K hi hk hz hg

end GeneralChart

local notation "k₀" => finrank ℂ E₀

section
variable {r h a D}
/-- One tuple of raw representatives supplies both coordinate blocks of the chart. -/
def GeneralChart.RawAt {x : D.Z.ratPt} (I : r.GeneralChart h a D x) : Prop :=
  ∃ w : Fin (I.n + I.C.dim) → D.Z.X.Raw,
    I.C.patch ⊆ Deng.BlockRead.logFrameLocus (Set.range D.w.hom)ᶜ w ∧
    (∀ z i, (I.C.e z).1 i = z.val.eval (w (i.castAdd I.C.dim))) ∧
    (∀ z l, (I.C.e z).2 l = z.val.eval (w (Fin.natAdd I.n l)))

end

/-- The only choices are made by the local general-monodromy theorem.
Neither a frame nor transition data need to be supplied by the caller. -/
theorem exists_generalChart_raw (x : D.Z.ratPt) :
    ∃ I : r.GeneralChart h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) D x,
      (∀ y ∈ I.C.patch, ∃ b : Deng.Equation (Set.range D.w.hom)ᶜ y,
        ∀ z ∈ I.C.patch, b.radius z = ∏ i ∈ normalAxes I.n I.C.dim, ‖I.t z i‖) ∧
      I.RawAt := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active x.val.support D.boundary.J)
  obtain ⟨C,_,he,hraw,hm⟩ := r.exists_resolved_general_weight_raw h D e.symm (W := Set.univ) univ_mem
  obtain ⟨s,hs,hsρ⟩ := exists_between C.pos
  obtain ⟨m,_,_,hg⟩ := hm hs hsρ
  refine ⟨⟨n,e.symm,C,s,m,hg⟩,?_,hraw⟩
  intro y hy
  obtain ⟨a,ha⟩ := he y hy
  refine ⟨a,fun z hz ↦ ?_⟩
  rw [ha z hz,prod_normalAxes]
  simp only [GeneralChart.t,crossingCoord,Mixed.join,Fin.append_left]

theorem exists_generalChart_equations (x : D.Z.ratPt) :
    ∃ I : r.GeneralChart h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) D x,
      ∀ y ∈ I.C.patch, ∃ b : Deng.Equation (Set.range D.w.hom)ᶜ y,
        ∀ z ∈ I.C.patch, b.radius z = ∏ i ∈ normalAxes I.n I.C.dim, ‖I.t z i‖ := by
  obtain ⟨I,he,_⟩ := r.exists_generalChart_raw h D x
  exact ⟨I,he⟩

theorem generalChart_nonempty (x : D.Z.ratPt) :
    Nonempty (r.GeneralChart h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) D x) := by
  exact ⟨(r.exists_generalChart_raw h D x).choose⟩

def generalChart (x : D.Z.ratPt) :
    r.GeneralChart h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) D x :=
  (r.exists_generalChart_raw h D x).choose

theorem generalChart_equations (x : D.Z.ratPt) :
    let I := r.generalChart h D x
    ∀ y ∈ I.C.patch, ∃ b : Deng.Equation (Set.range D.w.hom)ᶜ y,
      ∀ z ∈ I.C.patch, b.radius z = ∏ i ∈ normalAxes I.n I.C.dim, ‖I.t z i‖ :=
  (r.exists_generalChart_raw h D x).choose_spec.1

theorem generalChart_raw (x : D.Z.ratPt) : (r.generalChart h D x).RawAt :=
  (r.exists_generalChart_raw h D x).choose_spec.2

/-- The atlas on the entire resolved sheet, including its boundary. -/
def generalSystem : Descent.System (Set.range D.w.hom)ᶜ k₀ where
  snc := by
    rw [← complement_of_square D.square,← D.μ.over]
    exact D.snc
  chart x := (r.generalChart h D x).patch
  center x := (r.generalChart h D x).C.mem_patch
  compares i j := (r.generalChart h D i).compares (r.generalChart h D j)

/-- Holomorphic zero-weight extension for the given sheet, with no
unipotence or finite-order hypothesis. -/
def generalWeightBundle : ModSh (HolSheaf D.Z.ratPt) := (r.generalSystem h D).bundle

theorem generalWeightBundle_vbOfRank : (r.generalWeightBundle h D).VBOfRank k₀ :=
  (r.generalSystem h D).vbOfRank

theorem generalWeightBundle_vb : (r.generalWeightBundle h D).VB :=
  (r.generalWeightBundle_vbOfRank h D).vb

/-! ## Recognition in the original anchored fibre -/
open Descent

namespace GeneralChart
variable {r h a D} {x y z : D.Z.ratPt}
    (I : r.GeneralChart h a D x) (K : r.GeneralChart h a D y)

omit [IsOpenImmersion j.hom] in
theorem read_eq (u v : Fin k → HolOs z) :
    I.patch.read z u = K.patch.read z v ↔
      ∀ᶠ p in punct (Set.range D.w.hom)ᶜ z,
        I.m.generalFrame (I.t p.val) (repVec u p.val) =
          K.m.generalFrame (K.t p.val) (repVec v p.val) := by
  rw [Patch.read_apply,Patch.read_apply,germ_eq]
  exact ⟨fun h ↦ h.mono fun _ he ↦ a.symm.injective he,
    fun h ↦ h.mono fun _ he ↦ congrArg a.symm he⟩

omit [IsOpenImmersion j.hom] in
theorem weight_test (hz : z ∈ I.C.patch) (v : D.Z.ratPt → E₀) :
    germAt (Set.range D.w.hom)ᶜ z (fun w ↦ a.symm (v w)) ∈ LinearMap.range (I.patch.read z) ↔
      WeightNear I.patch.metric z (fun p ↦ (I.m.generalFrame (I.t p.val.val)).symm (v p.val.val)) := by
  rw [I.patch.mem_range hz]
  simp only [patch,LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

end GeneralChart

/-- Independence even from replacing a chosen chart by another one: the
criterion uses the genuine corrected frame in the alternative chart. -/
theorem generalWeight_iff {i z : D.Z.ratPt}
    (I : r.GeneralChart h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) D i)
    (hi : z ∈ I.C.patch) (v : D.Z.ratPt → E₀) :
    germAt (Set.range D.w.hom)ᶜ z (fun w ↦ (finBasis ℂ E₀).equivFun (v w)) ∈
      (r.generalSystem h D).lattice z ↔
    WeightNear I.patch.metric z (fun p ↦ (I.m.generalFrame (I.t p.val.val)).symm (v p.val.val)) := by
  let K := r.generalChart h D z
  have hz : z ∈ K.patch.U := K.C.mem_patch
  have he : LinearMap.range (I.patch.read z) = (r.generalSystem h D).lattice z :=
    le_antisymm (I.patch.range_le K.patch (I.compares K) hi hz)
      (K.patch.range_le I.patch (K.compares I) hz hi)
  rw [← he]
  exact I.weight_test hi v

/-- On overlaps `change` is uniquely determined by equality of the actual
single-valued sections on a punctured neighbourhood, including at a crossing. -/
theorem generalChange_spec (i j : D.Z.ratPt) {z : D.Z.ratPt}
    (hi : z ∈ (r.generalChart h D i).C.patch) (hj : z ∈ (r.generalChart h D j).C.patch)
    (u v : System.model D.Z k₀ z) :
    (r.generalSystem h D).change i j z u = v ↔
      ∀ᶠ p in punct (Set.range D.w.hom)ᶜ z,
        (r.generalChart h D i).m.generalFrame ((r.generalChart h D i).t p.val)
          (repVec (fun b ↦ u b) p.val) =
        (r.generalChart h D j).m.generalFrame ((r.generalChart h D j).t p.val)
          (repVec (fun b ↦ v b) p.val) :=
  ((r.generalSystem h D).change_spec i j hi hj u v).trans
    ((r.generalChart h D i).read_eq (r.generalChart h D j) _ _)

/-- On an arbitrary open of the resolved sheet, a representative in the
anchored fibre extends uniquely precisely when its corrected coordinates are
holomorphic off the divisor and have zero-weight growth near every centre.
The values assigned on the divisor do not enter either side. -/
theorem generalWeightSection_iff (W : TopologicalSpace.Opens D.Z.ratPt) (v : D.Z.ratPt → E₀) :
    (∃! s : (r.generalWeightBundle h D).Sec W, ∀ y, ∀ hy : y ∈ W,
      (show (r.generalSystem h D).lattice y from s y ⟨hy⟩).val =
        germAt (Set.range D.w.hom)ᶜ y (fun w ↦ (finBasis ℂ E₀).equivFun (v w))) ↔
    ∀ y ∈ W,
      let I := r.generalChart h D y
      WeightNear I.patch.metric y (fun p ↦ (I.m.generalFrame (I.t p.val.val)).symm (v p.val.val)) := by
  refine ((r.generalSystem h D).section_iff W (fun w ↦ (finBasis ℂ E₀).equivFun (v w))).trans ?_
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦
    r.generalWeight_iff h D (r.generalChart h D y) (r.generalChart h D y).C.mem_patch v

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.Patch.range_le
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.weightEquiv_germ
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.frameSec_res
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.change_reg
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.cocycle
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.changeSec_res
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.changeSec_cocycle
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.Descent.System.section_iff
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.meter_overlap
#print axioms Positive.Active.SelectedFrame.Restriction.GeneralChart.compares
#print axioms Positive.Active.SelectedFrame.Restriction.generalWeightBundle_vbOfRank
#print axioms Positive.Active.SelectedFrame.Restriction.generalWeightBundle_vb
#print axioms Positive.Active.SelectedFrame.Restriction.generalWeight_iff
#print axioms Positive.Active.SelectedFrame.Restriction.generalChange_spec
#print axioms Positive.Active.SelectedFrame.Restriction.generalWeightSection_iff

#print axioms Positive.Active.SelectedFrame.Restriction.generalChart_equations

#print axioms Positive.Active.SelectedFrame.Restriction.generalChart_raw
