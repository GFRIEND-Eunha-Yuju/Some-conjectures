import DengActiveLift
import DengLogChange

/-! # Reading the active logarithmic arrow on the interior

Invert the analytification of the *ordinary inclusion* where the logarithmic
parameters are units. This gives an identification with the ordinary cotangent
stalk, independent of any choice of coordinates. We compare both stalk tensors
and the contractions and matrix entries obtained after evaluation at the point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct

namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000

variable {Y : SchFT ℂ} {D E : Set Y.X} {x : Y.ratPt} {n m t : ℕ}
    {z : Fin n → Y.X.Os x.val.support} {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "φ" => Y.π.anHolMap cxPt
local notation "Ω" => RingSh.Map.pullMod (φ) (cotangent Y.π)
local notation "ΩD" => RingSh.Map.pullMod (φ) (logCotangent Y.π D)
local notation "ΩE" => RingSh.Map.pullMod (φ) (logCotangent Y.π E)

/-- The ordinary differentials `dzᵢ`, with scalars extended to holomorphic germs. -/
def ordinaryCoframe (c : Y.π.Chart x.val.support z) : Basis (Fin n) ((𝓐) x) ((Ω) x) :=
  ((φ).isBC_unitMod (cotangent Y.π) x).basis (cotangent.basis c)

theorem ordinaryCoframe_apply (c : Y.π.Chart x.val.support z) (i : Fin n) :
    ordinaryCoframe c i = (φ).unitMod _ x (cotangent.dx Y.π x.val.support (z i)) := by
  rw [ordinaryCoframe, IsBC.basis_apply, cotangent.basis_apply]
  rfl

/-- Analytic pullback of the actual map `Ω¹ → Ω¹(log D)`. -/
def ordinaryToLog (D : Set Y.X) : (Ω).Hom ((φ).pullMod (logCotangent Y.π D)) :=
  (φ).pullHom (logCotangent.inclusion Y.π D).homId

theorem ordinaryToLog_dx (D : Set Y.X) (x : Y.ratPt) (a : Y.X.Os x.val.support) :
    ordinaryToLog D x ((φ).unitMod _ x (cotangent.dx Y.π x.val.support a)) =
      (φ).unitMod _ x (logCotangent.dx Y.π D x.val.support a) := by
  rw [ordinaryToLog, RingSh.Map.pullHom_unitMod]
  exact congrArg ((φ).unitMod (logCotangent Y.π D) x) (logCotangent.inclusion_dx Y.π D _ _)

theorem ordinaryToLog_coframe (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
    (i : Fin n) : ordinaryToLog D x (ordinaryCoframe c.chart i) =
      (φ) x (z i) • logCoframe hD c i := by
  have hd := logCotangent.dx_α Y.π D (logChartSection hD.nc c i)
  rw [logChartSection_eq] at hd
  rw [ordinaryCoframe_apply, ordinaryToLog_dx, hd, map_smulₛₗ, logCoframe_apply]

/-- This square already commutes over the boundary. No inverse is used here. -/
theorem activeToFull_ordinaryToLog (s : D ⊆ E) (hD : SNC Y.π D) (x : Y.ratPt)
    (v : (Ω) x) : activeToFull s x (ordinaryToLog D x v) = ordinaryToLog E x v := by
  obtain ⟨z, c⟩ := hD.exists_logChart x.val.support rfl
  have e : (activeToFull s x).comp (ordinaryToLog D x) = ordinaryToLog E x := by
    apply (ordinaryCoframe (x := x) c.chart).ext
    intro i
    rw [LinearMap.comp_apply, ordinaryCoframe_apply, ordinaryToLog_dx, ordinaryToLog_dx,
      activeToFull_dx]
  exact DFunLike.congr_fun e v

theorem ordinaryToLog_bijective (hD : SNC Y.π D) (hx : x.val.support ∉ D) :
    Function.Bijective (ordinaryToLog D x) := by
  obtain ⟨z, c⟩ := hD.exists_logChart x.val.support rfl
  have hu (i) : IsUnit ((φ) x (z i)) := (c.isUnit_off hD.isClosed hx i).map ((φ) x)
  have e := ordinaryToLog_coframe (x := x) hD c
  exact ⟨diagonal_injective e (fun i ↦ (hu i).isRegular),
    fun w ↦ (diagonal_mem_range_iff e w).mpr (fun i ↦ (hu i).dvd)⟩

/-- From logarithmic to ordinary forms on the open complement. The definition
uses the inverse of the canonical inclusion, not a choice of log chart. -/
def ordinaryOff (hD : SNC Y.π D) (hx : x.val.support ∉ D) : (ΩD) x ≃ₗ[(𝓐) x] (Ω) x :=
  (LinearEquiv.ofBijective (ordinaryToLog D x) (ordinaryToLog_bijective hD hx)).symm

theorem ordinaryOff_symm (hD : SNC Y.π D) (hx : x.val.support ∉ D) (v : (Ω) x) :
    (ordinaryOff hD hx).symm v = ordinaryToLog D x v := rfl

theorem ordinaryOff_activeToFull (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x.val.support ∉ E) (v : (ΩD) x) :
    ordinaryOff hE hx (activeToFull s x v) = ordinaryOff hD (mt (@s _) hx) v := by
  apply (ordinaryOff hE hx).symm.injective
  rw [LinearEquiv.symm_apply_apply, ordinaryOff_symm, ← activeToFull_ordinaryToLog s hD,
    ← ordinaryOff_symm hD (mt (@s _) hx), LinearEquiv.symm_apply_apply]

/-- No basis or flatness assumption on the coefficient module. -/
def ordinaryTensorOff (hD : SNC Y.π D) (hx : x.val.support ∉ D) (B : ModSh.{0,0,0} (𝓐)) :
    (B.tensor (ΩD)) x ≃ₗ[(𝓐) x] (B.tensor (Ω)) x :=
  (ordinaryOff hD hx).lTensor (B x)

theorem ordinaryTensorOff_activeTensor (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x.val.support ∉ E) (B : ModSh.{0,0,0} (𝓐)) (w : (B.tensor (ΩD)) x) :
    ordinaryTensorOff hE hx B (activeTensor s B x w) =
      ordinaryTensorOff hD (mt (@s _) hx) B w := by
  change B x ⊗[(𝓐) x] (ΩD) x at w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a v =>
    rw [activeTensor_stalk, LinearMap.lTensor_tmul, ordinaryTensorOff, ordinaryTensorOff,
      LinearEquiv.lTensor_tmul, LinearEquiv.lTensor_tmul, ordinaryOff_activeToFull s hD hE hx]

section Coordinates
variable (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) (B x))

/-- The full germ-level identity, before any division or fibre evaluation. -/
theorem ordinaryTensor_repr (w : (B.tensor (Ω)) x) (i : Fin t) (k : Fin n) :
    (e.tensorProduct (logCoframe hD c)).repr ((ordinaryToLog D x).lTensor (B x) w) (i,k) =
      (φ) x (z k) * (e.tensorProduct (ordinaryCoframe c.chart)).repr w (i,k) := by
  have h : ∀ j : Fin t × Fin n, (ordinaryToLog D x).lTensor (B x)
      ((e.tensorProduct (ordinaryCoframe c.chart)) j) =
      (φ) x (z j.2) • (e.tensorProduct (logCoframe hD c)) j := by
    rintro ⟨a,b⟩
    rw [Basis.tensorProduct_apply, LinearMap.lTensor_tmul, ordinaryToLog_coframe hD c,
      TensorProduct.tmul_smul, Basis.tensorProduct_apply]
  exact diagonal_coord (t := fun j : Fin t × Fin n ↦ (φ) x (z j.2)) h w (i,k)

/-- Evaluated entries in the ordinary `dz` coframe. -/
def ordinaryEntry (chart : Y.π.Chart x.val.support z) (e : Basis (Fin t) ((𝓐) x) (B x))
    (w : (B.tensor (Ω)) x) (i : Fin t) (k : Fin n) : ℂ :=
  fibreEval x ((e.tensorProduct (ordinaryCoframe chart)).repr w (i,k))

/-- The actual ordinary entry is the log entry divided by the nonzero
coordinate value. Only this last division needs the interior hypothesis. -/
theorem ordinaryEntry_off (hx : x.val.support ∉ D) (w : (B.tensor (ΩD)) x)
    (i : Fin t) (k : Fin n) :
    ordinaryEntry c.chart e (ordinaryTensorOff hD hx B w) i k =
      logEntry hD c e w i k / x.val.evalOs (z k) := by
  have he := ordinaryTensor_repr hD c e (ordinaryTensorOff hD hx B w) i k
  have hv : (ordinaryToLog D x).lTensor (B x) (ordinaryTensorOff hD hx B w) = w :=
    (ordinaryTensorOff hD hx B).symm_apply_apply w
  rw [hv] at he
  rw [eq_div_iff (interior_ne hD c hx k), mul_comm, logEntry, he, map_mul, ordinaryEntry]
  exact congrArg (· * _) (Y.π.value_anHolMap x (z k)).symm

end Coordinates

/-- Compare the active ordinary entries directly with the entries of their
actual image, without requiring a log chart for the smaller boundary. -/
theorem ordinaryEntry_activeTensor (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x.val.support ∉ E) (c : IsLogChart Y.π E x.val.support z)
    (e : Basis (Fin t) ((𝓐) x) (B x)) (w : (B.tensor (ΩD)) x) (i : Fin t) (k : Fin n) :
    ordinaryEntry c.chart e (ordinaryTensorOff hD (mt (@s _) hx) B w) i k =
      logEntry hE c e (activeTensor s B x w) i k / x.val.evalOs (z k) := by
  rw [← ordinaryTensorOff_activeTensor s hD hE hx, ordinaryEntry_off hE c e hx]

/-- Off the full boundary the same coordinates can be used in either log
chart. This is only a statement at `x`, not an equality of the supports. -/
theorem logChart_off_iff (s : D ⊆ E) (hE : SNC Y.π E) (hx : x.val.support ∉ E) :
    IsLogChart Y.π D x.val.support z ↔ IsLogChart Y.π E x.val.support z := by
  have h : D =ᶠ[𝓝 x.val.support] E := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hx] with p hp
    exact ⟨fun ha ↦ s ha, fun he ↦ (hp he).elim⟩
  have e := boundaryIdeal_stalk_eq_of_eventuallyEq h
  exact ⟨fun c ↦ ⟨c.chart, e.symm.trans c.eqn⟩, fun c ↦ ⟨c.chart, e.trans c.eqn⟩⟩

section Evaluation
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Ordinary directional evaluation on the pulled-back cotangent module. -/
def ordinaryDirectional (c : Y.π.Chart x.val.support z) (v : Cn n) :
    (Ω) x →ₛₗ[fibreEval x] ℂ := basisEval (fibreEval x) (ordinaryCoframe c) v

theorem ordinaryDirectional_basis (c : Y.π.Chart x.val.support z) (v : Cn n) (i : Fin n) :
    ordinaryDirectional c v (ordinaryCoframe c i) = v i := basisEval_basis _ _ _ i

theorem ordinaryDirectional_eq (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
    (hx : x.val.support ∉ D) (v : Cn n) :
    ordinaryDirectional c.chart v = (directional hD c v).comp (ordinaryToLog D x) := by
  apply (ordinaryCoframe c.chart).ext
  intro i
  rw [ordinaryDirectional_basis, LinearMap.comp_apply, ordinaryCoframe_apply, ordinaryToLog_dx,
    directional_dx hD c hx]

theorem ordinaryDirectional_off (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
    (hx : x.val.support ∉ D) (v : Cn n) (a : (ΩD) x) :
    ordinaryDirectional c.chart v (ordinaryOff hD hx a) = directional hD c v a := by
  rw [ordinaryDirectional_eq hD c hx, LinearMap.comp_apply, ← ordinaryOff_symm hD hx,
    LinearEquiv.symm_apply_apply]

/-- On every ordinary differential, not just on the coordinates, the
functional evaluates the actual tangent vector of the analytification. -/
theorem ordinaryDirectional_derHol_dx (hD : SNC Y.π D) (hx : x.val.support ∉ D)
    {w : Fin n → Y.X.Raw} (hw : x ∈ logFrameLocus D w) (u : Tg x) (a : Y.X.Os x.val.support) :
    ordinaryDirectional hw.2.chart (derHol (logFrameCoords w) x u)
      ((φ).unitMod _ x (cotangent.dx Y.π x.val.support a)) = Y.π.tgToTangent x u a := by
  rw [ordinaryDirectional_eq hD hw.2 hx, LinearMap.comp_apply, ordinaryToLog_dx,
    ← tangentOfLog_directional hD hw.2 hx hw.1 (fun _ ↦ rfl) u, tangentOfLog_apply]

theorem fibrePair_ordinaryTensorOff (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
    (hx : x.val.support ∉ D) (b : B x →ₛₗ[fibreEval x] H) (v : Cn n) (w : (B.tensor (ΩD)) x) :
    fibrePair b (ordinaryDirectional c.chart v) (ordinaryTensorOff hD hx B w) =
      fibrePair b (directional hD c v) w := by
  change B x ⊗[(𝓐) x] (ΩD) x at w
  induction w using TensorProduct.inductionOn with
  | tmul a r =>
    rw [ordinaryTensorOff, LinearEquiv.lTensor_tmul, fibrePair_tmul, fibrePair_tmul,
      ordinaryDirectional_off hD c hx]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The active and full charts can have unrelated representatives and indices.
Their ordinary functionals agree because they agree on *all* differentials. -/
theorem ordinaryDirectional_derHol_eq (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hxD : x.val.support ∉ D) (hxE : x.val.support ∉ E)
    {r : Fin n → Y.X.Raw} {w : Fin m → Y.X.Raw}
    (hr : x ∈ logFrameLocus D r) (hw : x ∈ logFrameLocus E w) (u : Tg x) :
    ordinaryDirectional hr.2.chart (derHol (logFrameCoords r) x u) =
      ordinaryDirectional hw.2.chart (derHol (logFrameCoords w) x u) := by
  apply (ordinaryCoframe (x := x) hr.2.chart).ext
  intro i
  rw [ordinaryCoframe_apply, ordinaryDirectional_derHol_dx hD hxD hr,
    ordinaryDirectional_derHol_dx hE hxE hw]

/-- Contraction by the very same analytic tangent vector, computed in two
different log charts. No change-of-frame or boundary equality is assumed. -/
theorem fibrePair_activeTensor_derHol (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (hx : x.val.support ∉ E) {r : Fin n → Y.X.Raw} {w : Fin m → Y.X.Raw}
    (hr : x ∈ logFrameLocus D r) (hw : x ∈ logFrameLocus E w) (u : Tg x)
    (b : B x →ₛₗ[fibreEval x] H) (a : (B.tensor (ΩD)) x) :
    fibrePair b (directional hE hw.2 (derHol (logFrameCoords w) x u)) (activeTensor s B x a) =
      fibrePair b (directional hD hr.2 (derHol (logFrameCoords r) x u)) a := by
  rw [← fibrePair_ordinaryTensorOff hE hw.2 hx,
    ← fibrePair_ordinaryTensorOff hD hr.2 (mt (@s _) hx),
    ordinaryTensorOff_activeTensor s hD hE hx,
    ordinaryDirectional_derHol_eq hD hE (mt (@s _) hx) hx hr hw]

end Evaluation

namespace ActiveLift
variable {s : D ⊆ E}
  {T : LocalArrow P (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π E)))}
  (a : ActiveLift (Y := Y) (P := P) (B := B) s T)
  (hD : SNC Y.π D) (hE : SNC Y.π E) (hx : x.val.support ∉ E)

/-- The lifted arrow has the same ordinary tensor on every interior stalk. -/
theorem ordinary_eq (u : P x) :
    ordinaryTensorOff hD (mt (@s _) hx) B (a.small.glue x u) =
      ordinaryTensorOff hE hx B (T.glue x u) := by
  rw [← ActiveLift.apply s a x u, ordinaryTensorOff_activeTensor s hD hE hx]

/-- Read the smaller arrow in the ordinary chart of the larger boundary. -/
theorem ordinary_entry (c : IsLogChart Y.π E x.val.support z)
    (e : Basis (Fin t) ((𝓐) x) (B x)) (u : P x) (i : Fin t) (k : Fin n) :
    ordinaryEntry c.chart e (ordinaryTensorOff hD (mt (@s _) hx) B (a.small.glue x u)) i k =
      logEntry hE c e (T.glue x u) i k / x.val.evalOs (z k) := by
  rw [ordinaryEntry_activeTensor s hD hE hx c, ActiveLift.apply s a x u]

theorem ordinary_pair {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : IsLogChart Y.π E x.val.support z) (b : B x →ₛₗ[fibreEval x] H) (v : Cn n) (u : P x) :
    fibrePair b (ordinaryDirectional c.chart v)
      (ordinaryTensorOff hD (mt (@s _) hx) B (a.small.glue x u)) =
        fibrePair b (directional hE c v) (T.glue x u) := by
  rw [a.ordinary_eq hD hE hx, fibrePair_ordinaryTensorOff hE c hx]

section Columns
variable {ι V W H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : ι → WeightChart E P B V W)
    {hv : (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π E))).VB}
    {hc : ∀ x, ∃ i, x ∈ (F i).U}
    {ho : LocalMatrix.Compatible (fun i ↦ (F i).matrix hE) E}
    (L : ActiveLift (Y := Y) (P := P) (B := B) s
      (LocalMatrix.arrow (fun i ↦ (F i).matrix hE) hE hv hc ho))

/-- For the genuine lifted columns the ordinary entries come directly from the
punctured matrix `A`, not from a choice of holomorphic extensions. -/
theorem weight_entry (i : ι) (p : OffOn E (F i).U)
    (e : Basis (Fin (F i).t) ((𝓐) p.val.val) (B p.val.val))
    (he : ∀ k, e k = (F i).v k p.val.val) (j : Fin (F i).r) (k : Fin (F i).t) (l : Fin (F i).n) :
    ordinaryEntry ((F i).locus p.property).2.chart e
      (ordinaryTensorOff hD (mt (@s _) p.val.property) B
        (L.small.glue p.val.val ((F i).u j p.val.val))) k l =
      (F i).A l p (Pi.single j 1) k / logFrameCoords (F i).w p.val.val l := by
  rw [L.ordinary_entry hD hE p.val.property ((F i).locus p.property).2,
    (LocalMatrix.arrow (fun i ↦ (F i).matrix hE) hE hv hc ho).glue_eq i _ p.property]
  exact congrArg (· / logFrameCoords (F i).w p.val.val l) ((F i).entry hE p e he j k l)

/-- The full-boundary column test computes the ordinary evaluation of the lift. -/
theorem weight_test (i : ι) (hi : x ∈ (F i).U) (c : IsLogChart Y.π E x.val.support z)
    (b : B x →ₛₗ[fibreEval x] H) (v : Cn n) (j : Fin (F i).r) :
    fibrePair b (ordinaryDirectional c.chart v)
      (ordinaryTensorOff hD (mt (@s _) hx) B (L.small.glue x ((F i).u j x))) =
        (F i).test hE ⟨⟨x,hx⟩,hi⟩ b (directional hE c v) j := by
  have e : (LocalMatrix.arrow (fun i ↦ (F i).matrix hE) hE hv hc ho).glue x ((F i).u j x) =
      ((F i).matrix hE).col j x :=
    LocalMatrix.arrow_col (fun i ↦ (F i).matrix hE) hE hv hc ho i hi j
  rw [L.ordinary_pair hD hE hx c, e]
  exact (F i).pair_column hE ⟨⟨x,hx⟩,hi⟩ b (directional hE c v) j

/-- In an arbitrary active chart, the lifted ordinary form contracts against
the actual analytic tangent using the derivatives of the original coordinates. -/
theorem weight_derHol (i : ι) (hi : x ∈ (F i).U) {r : Fin n → Y.X.Raw}
    (hr : x ∈ logFrameLocus D r) (b : B x →ₛₗ[fibreEval x] H) (u : Tg x) (j : Fin (F i).r) :
    fibrePair b (ordinaryDirectional hr.2.chart (derHol (logFrameCoords r) x u))
      (ordinaryTensorOff hD (mt (@s _) hx) B (L.small.glue x ((F i).u j x))) =
      ∑ ik : Fin (F i).t × Fin (F i).n,
        (F i).A ik.2 ⟨⟨x,hx⟩,hi⟩ (Pi.single j 1) ik.1 •
          (derHol (logFrameCoords (F i).w) x u ik.2 / logFrameCoords (F i).w x ik.2) •
            b ((F i).v ik.1 x) := by
  have hw := (F i).locus hi
  rw [ordinaryDirectional_derHol_eq hD hE (mt (@s _) hx) hx hr hw,
    L.weight_test hD hE hx F i hi hw.2, WeightChart.test]
  refine Finset.sum_congr rfl fun ik _ ↦ ?_
  rw [directional_logCoframeRaw_derHol hE hw.2 hx hw.1 (fun _ ↦ rfl) hw]

/-- In active coordinates the change of chart is the ordinary Jacobian.
Only a holomorphic left inverse as a germ is needed, as in `WeightChart.test_fderiv`. -/
theorem weight_fderiv (i : ι) (hi : x ∈ (F i).U) {r : Fin n → Y.X.Raw}
    (hr : x ∈ logFrameLocus D r) {ψ : Cn n → Y.ratPt} (hψ : HolAt ψ (logFrameCoords r x))
    (hl : ψ ∘ logFrameCoords r =ᶠ[𝓝 x] id) (b : B x →ₛₗ[fibreEval x] H)
    (v : Cn n) (j : Fin (F i).r) :
    fibrePair b (ordinaryDirectional hr.2.chart v)
      (ordinaryTensorOff hD (mt (@s _) hx) B (L.small.glue x ((F i).u j x))) =
      ∑ ik : Fin (F i).t × Fin (F i).n,
        (F i).A ik.2 ⟨⟨x,hx⟩,hi⟩ (Pi.single j 1) ik.1 •
          (fderiv ℂ (logFrameCoords (F i).w ∘ ψ) (logFrameCoords r x) v ik.2 /
            logFrameCoords (F i).w x ik.2) • b ((F i).v ik.1 x) := by
  have c := (logChart_off_iff s hE hx).mp hr.2
  exact (L.weight_test hD hE hx F i hi c b v j).trans
    ((F i).test_fderiv hE c hx hi hr.1 (fun _ ↦ rfl) hψ hl b v j)

end Columns
end ActiveLift

#print axioms ordinaryToLog_coframe
#print axioms activeToFull_ordinaryToLog
#print axioms ordinaryToLog_bijective
#print axioms ordinaryOff_activeToFull
#print axioms ordinaryTensorOff_activeTensor
#print axioms ordinaryTensor_repr
#print axioms ordinaryEntry_off
#print axioms ordinaryEntry_activeTensor
#print axioms logChart_off_iff
#print axioms ordinaryDirectional_derHol_dx
#print axioms ordinaryDirectional_derHol_eq
#print axioms fibrePair_ordinaryTensorOff
#print axioms fibrePair_activeTensor_derHol
#print axioms ActiveLift.ordinary_eq
#print axioms ActiveLift.ordinary_entry
#print axioms ActiveLift.ordinary_pair
#print axioms ActiveLift.weight_entry
#print axioms ActiveLift.weight_test
#print axioms ActiveLift.weight_derHol
#print axioms ActiveLift.weight_fderiv

end Positive.Active.Deng.BlockRead
end
