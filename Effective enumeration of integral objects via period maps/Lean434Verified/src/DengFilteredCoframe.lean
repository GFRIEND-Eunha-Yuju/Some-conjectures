import DengFilteredAction
import DengLogChange
import DengSchwarzNear

/-! # From filtered component actions to a logarithmic sheaf morphism

Only the cotangent factor needs a local frame. We test an arbitrary regular
map into a tensor of filtered readings against regular dual germs, reduce to
`homRegAt_ext_off`, and use the actual change of logarithmic coordinates on
the interior. Neither filtered sheaf has to be locally free.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng.FilteredReadings
open AlgebraicBlocks BlockRead
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {ι κ E F H K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {C : FilteredReadings D U ι E H} {C' : FilteredReadings D U κ F K}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

/-- Ordinary evaluation is semilinear over the residue map, even when the
storage space carries no topology. -/
def offLinear (C : FilteredReadings D U ι E H) (p : OffOn D U) :
    C.toMod p.val.val →ₛₗ[fibreEval p.val.val] E where
  toFun := C.offValue p
  map_add' := by rintro ⟨_,s,_,rfl⟩ ⟨_,t,_,rfl⟩; rfl
  map_smul' := by
    rintro a ⟨_,s,_,rfl⟩
    change (a : HolOs p.val.val).rep p.val.val • s p = HolRing.value a • s p
    rw [HolOs.rep_self]
    rfl

section Tensor
variable {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- Contract the bundle factor and read the filtered factor. This is the
`fibrePair` formula without a norm on the storage space. -/
def tensorValue (C : FilteredReadings D U ι E H) (p : OffOn D U)
    (d : M p.val.val →ₛₗ[fibreEval p.val.val] ℂ) :
    (C.toMod.tensor M) p.val.val →ₛₗ[fibreEval p.val.val] E :=
  (TensorProduct.rid ℂ E).toLinearMap.comp (TensorProduct.map (C.offLinear p) d)

theorem tensorValue_tmul (p : OffOn D U) (d : M p.val.val →ₛₗ[fibreEval p.val.val] ℂ)
    (v : C.toMod p.val.val) (w : M p.val.val) :
    C.tensorValue (M := M) p d (v ⊗ₜ[𝓐 p.val.val] w) = d w • C.offValue p v := by
  change (TensorProduct.rid ℂ E) (TensorProduct.map (C.offLinear p) d (v ⊗ₜ[𝓐 p.val.val] w)) = _
  rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
  rfl

private def projectRight (B : ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (d : M y →ₗ[𝓐 y] (𝓐) y) : (B.tensor M) y →ₗ[𝓐 y] B y :=
  B.tensorRid.toHom.stalk y ∘ₗ TensorProduct.map LinearMap.id d

private theorem projectRight_tmul (B : ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (d : M y →ₗ[𝓐 y] (𝓐) y) (v : B y) (w : M y) :
    projectRight (M := M) B d (v ⊗ₜ[𝓐 y] w) = d w • v := by
  change B.tensorRid.stalk y (TensorProduct.map LinearMap.id d (v ⊗ₜ[𝓐 y] w)) = _
  rw [ModSh.tensorRid_stalk, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply]

private theorem projectRight_ext {B : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (hM : M.VB)
    {t u : (B.tensor M) y}
    (he : ∀ d : M y →ₗ[𝓐 y] (𝓐) y, projectRight (M := M) B d t = projectRight (M := M) B d u) :
    t = u := by
  classical
  obtain ⟨I, _, W, hW, h⟩ := hM y
  obtain ⟨_, _, hb⟩ := ModSh.freeOn_iff_basis.mp h
  obtain ⟨b, _⟩ := hb y (mem_of_mem_nhds hW)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B y) b
  apply e.injective
  refine Finsupp.ext fun i ↦ ?_
  have hcoord (v : (B y) ⊗[𝓐 y] (M y)) : e v i = projectRight (M := M) B (b.coord i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul v w =>
      rw [projectRight_tmul, Basis.coord_apply]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b v w i
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, map_add]
  rw [hcoord, hcoord, he]

private theorem offValue_projectRight (p : OffOn D U) (d : M p.val.val →ₗ[𝓐 p.val.val] (𝓐) p.val.val)
    (t : (C.toMod.tensor M) p.val.val) :
    C.offValue p (projectRight (M := M) C.toMod d t) =
      C.tensorValue (M := M) p ((fibreEval p.val.val).toSemilinearMap.comp d) t := by
  change C.offLinear p (projectRight (M := M) C.toMod d t) = _
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [projectRight_tmul, map_smulₛₗ, tensorValue_tmul (C := C) (M := M)]; rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add]

/-- Tensor-valued morphisms are determined by interior values. The dual at
`y` is extended through the internal Hom of the *bundle* `M` alone. -/
theorem homRegAt_tensor_ext_off (hM : M.VB)
    {f g : ∀ z : Y.ratPt, C.toMod z →ₗ[𝓐 z] (C'.toMod.tensor M) z}
    (hf : C.toMod.HomRegAt (C'.toMod.tensor M) y f)
    (hg : C.toMod.HomRegAt (C'.toMod.tensor M) y g)
    (he : ∀ᶠ (p : OffOn D U) in punctOn D y U, ∀ (v : C.toMod p.val.val) (d : M p.val.val →ₛₗ[fibreEval p.val.val] ℂ),
      C'.tensorValue (M := M) p d (f p.val.val v) = C'.tensorValue (M := M) p d (g p.val.val v)) :
    f y = g y := by
  refine LinearMap.ext fun v ↦ projectRight_ext (B := C'.toMod) (y := y) hM fun d ↦ ?_
  obtain ⟨a, ha, ea⟩ := (hM.fp.ihom (𝓐).self).exists_regAt (x := y) d
  have ha' : M.HomRegAt (𝓐).self y a := (hM.fp.regAt_ihom (N := (𝓐).self) (x := y) (f := a)).mp ha
  have hr : (C'.toMod.tensor M).HomRegAt C'.toMod y (fun z ↦ projectRight (M := M) (y := z) C'.toMod (a z)) :=
    (C'.toMod.tensorRid.toHom.homRegAt y).comp
      ((C'.toMod.homRegAt_id y).tensor ha')
  let k := fun z : Y.ratPt ↦ projectRight (M := M) C'.toMod (y := z) (a z)
  have h := homRegAt_ext_off (C := C) (C' := C') (y := y)
    (f := fun z ↦ (k z).comp (f z)) (g := fun z ↦ (k z).comp (g z))
    (hr.comp hf) (hr.comp hg) (by
      filter_upwards [he] with p hp w
      have eq := offValue_projectRight (C := C') (M := M) p (a p.val.val)
      exact (eq (f p.val.val w)).trans ((hp w ((fibreEval p.val.val).toSemilinearMap.comp (a p.val.val))).trans
        (eq (g p.val.val w)).symm))
  have hv := LinearMap.congr_fun h.self_of_nhds v
  change k y (f y v) = k y (g y v) at hv
  have ek : k y = projectRight (M := M) C'.toMod d :=
    congrArg (fun e ↦ projectRight (M := M) (y := y) C'.toMod e) ea
  rw [ek] at hv
  exact hv

theorem hom_tensor_ext_off (hM : M.VB) {f g : C.toMod.Hom (C'.toMod.tensor M)}
    (he : ∀ (p : OffOn D U) (v : C.toMod p.val.val) (d : M p.val.val →ₛₗ[fibreEval p.val.val] ℂ),
      C'.tensorValue (M := M) p d (f p.val.val v) = C'.tensorValue (M := M) p d (g p.val.val v)) :
    f = g := by
  refine ModSh.Hom.ext (funext fun z ↦ ?_)
  exact homRegAt_tensor_ext_off (C := C) (C' := C') hM (f.homRegAt z) (g.homRegAt z)
    (Eventually.of_forall he)

end Tensor

namespace Coframe
variable {n m : ℕ} {w : Fin n → Y.X.Raw} {s : Fin m → Y.X.Raw}
    (hD : SNC Y.π D)

section Axes
variable {X : Type} [TopologicalSpace X] [Plots X] {x : X} {φ : X → Cn n}

/-- Coordinate description also usable on `OffOn`, where lifts live. -/
def axisIn (φ : X → Cn n) (x : X) (i : Fin n) : Tg x :=
  Function.invFun (derHol φ x) (Pi.single i (φ x i))

theorem derHol_axisIn (hφ : HolIsoAt φ x) (i : Fin n) :
    derHol φ x (axisIn φ x i) = Pi.single i (φ x i) :=
  Function.rightInverse_invFun ((bijective_derHol_iff φ x).mpr hφ.bijective_dHol).2 _

/-- The inverse derivative chosen pointwise really acts holomorphically
on every scalar probe. We use a single inverse germ, not continuity of choice. -/
theorem holAt_derHol_axisIn (hφ : HolIsoAt φ x) {f : X → ℂ} (hf : HolAt f x) (i : Fin n) :
    HolAt (fun z ↦ derHol f z (axisIn φ z i)) x := by
  obtain ⟨c, hc, hl, _⟩ := hφ.exists_inverse
  have hf' : HolAt f (c (φ x)) := by rw [show c (φ x) = x from hl.eq_of_nhds]; exact hf
  have hg : HolAt (f ∘ c) (φ x) := hf'.comp hc
  have hd : AnalyticAt ℂ (fun t : Cn n ↦ fderiv ℂ (f ∘ c) t (Pi.single i 1)) (φ x) :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Cn n)).analyticAt _).comp hg.analyticAt.fderiv
  have hi : AnalyticAt ℂ (fun t : Cn n ↦ t i) (φ x) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt _
  have ha : AnalyticAt ℂ (fun t : Cn n ↦ fderiv ℂ (f ∘ c) t (Pi.single i (t i))) (φ x) := by
    refine (hi.smul hd).congr (Eventually.of_forall fun t ↦ ?_)
    change t i • fderiv ℂ (f ∘ c) t (Pi.single i 1) = _
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ((holAt_iff.mpr ha).comp hφ.holAt).congr ?_
  filter_upwards [hφ.eventually, hφ.holAt.continuousAt.eventually hg.eventually,
    (hl.fun_comp f).eventuallyEq_nhds] with z hz hgz he
  have e : (fun r ↦ (f ∘ c) (φ r)) =ᶠ[𝓝 z] f := he
  have d := derHol_fun hgz hz.holAt (axisIn φ z i)
  rw [derHol_congr e, derHol_axisIn hz] at d
  exact d.symm

/-- The vector dual to `dlog wᵢ` off the boundary. Its ordinary coordinate
is `wᵢ ∂/∂wᵢ`, including the unit coordinates of a mixed SNC chart. -/
def logAxis (w : Fin n → Y.X.Raw) (y : Y.ratPt) (i : Fin n) : Tg y :=
  axisIn (logFrameCoords w) y i

theorem derHol_logAxis (hw : y ∈ logFrameLocus D w) (i : Fin n) :
    derHol (logFrameCoords w) y (logAxis w y i) = Pi.single i (logFrameCoords w y i) :=
  derHol_axisIn (φ := logFrameCoords w) (holIsoAt_logFrame w hw) i

/-- In particular this pushes the vector differentiating a lift on `OffOn`
to the vector on the actual base used in the operator bound. -/
theorem dHol_axisIn {a : X → Y.ratPt} (ha : HolIsoAt a x) (hw : a x ∈ logFrameLocus D w) (i : Fin n) :
    dHol a x (axisIn (logFrameCoords w ∘ a) x i) = logAxis w (a x) i := by
  have hi : HolIsoAt (logFrameCoords w) (a x) := holIsoAt_logFrame w hw
  apply ((bijective_derHol_iff _ _).mpr hi.bijective_dHol).1
  rw [derHol_dHol hi.holAt ha.holAt, derHol_logAxis hw]
  exact derHol_axisIn (hi.comp ha) i

open PolyDisc in
/-- Transfer a genuine log-box plot to the algebraic coframe. Only a germ
identity for the projection is used, never a derivative of `logBranch`. -/
theorem dHol'_logVector {B : Finset (Fin n)} {a z : Cn n} {c : Cn n → Y.ratPt}
    (hw : y ∈ logFrameLocus D w) (hc : HolAt c z) (e : c z = y)
    (ha : ∀ i ∈ B, a i = 0) (he : logFrameCoords w ∘ c =ᶠ[𝓝 z] fun t ↦ a + logProjection B t)
    (i : Fin n) : dHol' c e ((tgModel z).symm (logVector B a z i)) = logAxis w y i := by
  subst y
  have hi : HolIsoAt (logFrameCoords w) (c z) := holIsoAt_logFrame w hw
  apply ((bijective_derHol_iff _ _).mpr hi.bijective_dHol).1
  rw [dHol'_rfl, derHol_dHol hi.holAt hc, derHol_logAxis hw]
  have d := derHol_tgModel_symm (hi.holAt.comp hc) (logVector B a z i)
  rw [he.fderiv_eq, fderiv_const_add, logVector_push ha] at d
  rw [show logFrameCoords w (c z) = a + logProjection B z from he.eq_of_nhds]
  exact d

end Axes

include hD in
/-- Reconstruction in the true tangent space, not in a fixed chart model. -/
theorem sum_logAxis (hy : y.val.support ∉ D) (hw : y ∈ logFrameLocus D w) (u : Tg y) :
    ∑ i, (derHol (logFrameCoords w) y u i / logFrameCoords w y i) • logAxis w y i = u := by
  apply ((bijective_derHol_iff (logFrameCoords w) y).mpr (holIsoAt_logFrame w hw).bijective_dHol).1
  simp only [map_sum, map_smul, derHol_logAxis hw]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    exact div_mul_cancel₀ _ (show logFrameCoords w y j ≠ 0 from interior_ne hD hw.2 hy j)
  · intro i _ hij
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
  · simp

include hD in
private theorem hasFrame (y : Y.ratPt) : ∃ (n : ℕ) (w : Fin n → Y.X.Raw), y ∈ logFrameLocus D w := by
  obtain ⟨z, hz⟩ := hD.exists_logChart y.val.support rfl
  choose w hw he using fun i ↦ Y.X.exists_regAt (z i)
  exact ⟨_, w, hw, by simp_rw [he]; exact hz⟩

include hD in
private theorem exists_logFibre (hy : y.val.support ∉ D) (u : Tg y) :
    ∃ d : (Ω) y →ₛₗ[fibreEval y] ℂ, ∀ {k : ℕ} (t : Fin k → Y.X.Raw),
      y ∈ logFrameLocus D t → ∀ j, d (logCoframeRaw hD t j y) =
        derHol (logFrameCoords t) y u j / logFrameCoords t y j := by
  obtain ⟨n, w, hw⟩ := hasFrame hD y
  refine ⟨directional hD hw.2 (derHol (logFrameCoords w) y u), ?_⟩
  intro k t ht j
  exact directional_logCoframeRaw_derHol hD hw.2 hy hw.1 (fun _ ↦ rfl) ht u j

/-- A tangent defines a single logarithmic fibre functional *on the interior*.
The chart used to produce it does not occur in the evaluation formula. -/
def logFibre (hy : y.val.support ∉ D) (u : Tg y) : (Ω) y →ₛₗ[fibreEval y] ℂ :=
  (exists_logFibre hD hy u).choose

theorem logFibre_apply (hy : y.val.support ∉ D) (hw : y ∈ logFrameLocus D w) (u : Tg y) (i : Fin n) :
    logFibre hD hy u (logCoframeRaw hD w i y) =
      derHol (logFrameCoords w) y u i / logFrameCoords w y i :=
  (exists_logFibre hD hy u).choose_spec w hw i

theorem logFibre_directional (hy : y.val.support ∉ D) (hw : y ∈ logFrameLocus D w) (u : Tg y) :
    logFibre hD hy u = directional hD hw.2 (derHol (logFrameCoords w) y u) := by
  apply (logCoframe hD hw.2).ext
  intro i
  rw [directional_basis, ← logCoframeRaw_apply hD w hw.2]
  exact logFibre_apply hD hy hw u i

/-- No missing fibre tests: every residue-linear functional is evaluation
on an actual analytic tangent. In particular no splitting of the readings
is needed in order to use tensor-valued extensionality. -/
theorem logFibre_surjective (hy : y.val.support ∉ D) : Function.Surjective (logFibre hD hy) := by
  intro d
  obtain ⟨n, w, hw⟩ := hasFrame hD y
  obtain ⟨u, hu⟩ := ((bijective_derHol_iff (logFrameCoords w) y).mpr
    (holIsoAt_logFrame w hw).bijective_dHol).2 (fun i ↦ d (logCoframeRaw hD w i y) * logFrameCoords w y i)
  refine ⟨u, (logCoframe hD hw.2).ext fun i ↦ ?_⟩
  rw [← logCoframeRaw_apply hD w hw.2, logFibre_apply hD hy hw, hu]
  exact mul_div_cancel_right₀ _ (show logFrameCoords w y i ≠ 0 from interior_ne hD hw.2 hy i)

/-- Change of frame for dual vectors: both sides lie in the same `Tg y`,
even for charts with differently indexed coordinates. -/
theorem logAxis_change (hy : y.val.support ∉ D) (hw : y ∈ logFrameLocus D w)
    (s : Fin m → Y.X.Raw) (j : Fin m) :
    ∑ i, logFibre hD hy (logAxis s y j) (logCoframeRaw hD w i y) • logAxis w y i = logAxis s y j := by
  simp only [logFibre_apply hD hy hw]
  exact sum_logAxis hD hy hw _

variable {A : Fin n → OffOn D U → E →ₗ[ℂ] F} {B : Fin m → OffOn D U → E →ₗ[ℂ] F}

/-- The intrinsic tangent test of an array of punctured coefficients. -/
def read (w : Fin n → Y.X.Raw) (A : Fin n → OffOn D U → E →ₗ[ℂ] F)
    (p : OffOn D U) (v : E) : Tg p.val.val →ₗ[ℂ] F where
  toFun u := ∑ i, (derHol (logFrameCoords w) p.val.val u i / logFrameCoords w p.val.val i) • A i p v
  map_add' := by
    intro u t
    simp only [map_add, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply,
      Finset.smul_sum]

include hD in
/-- It suffices to check the finitely many source axes, also when the
comparison `L` is computed in a different chart. -/
theorem read_eq_of_axes {p : OffOn D U} (hw : p.val.val ∈ logFrameLocus D w) (v : E)
    (L : Tg p.val.val →ₗ[ℂ] F) (he : ∀ i, A i p v = L (logAxis w p.val.val i)) :
    read w A p v = L := by
  refine LinearMap.ext fun u ↦ ?_
  have h := congrArg L (sum_logAxis hD p.val.property hw u)
  rw [map_sum] at h
  simp only [map_smul, ← he] at h
  exact h

/-- Sum in the genuine analytic tensor stalk. Totalization of each component
is used only to give the raw family required by `LocalArrow`. -/
def assemble (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (w : Fin n → Y.X.Raw) (A : Fin n → OffOn D U → E →ₗ[ℂ] F) (x : Y.ratPt) :
    C.toMod x →ₗ[𝓐 x] (C'.toMod.tensor Ω) x :=
  ∑ i, ((TensorProduct.mk (𝓐 x) (C'.toMod x) ((Ω) x)).flip (logCoframeRaw hD w i x)).comp
    (ActionNear.localMap C C' (A i) x)

theorem assemble_apply (v : C.toMod y) :
    assemble hD C C' w A y v = ∑ i,
      (show C'.toMod y from ActionNear.localMap C C' (A i) y v) ⊗ₜ[𝓐 y] logCoframeRaw hD w i y := by
  rw [assemble, LinearMap.sum_apply]
  rfl

/-- Component `ActionNear` at one centre gives regularity as a morphism
on a neighbourhood, with the pulled back log cotangent as second factor. -/
theorem assemble_homRegAt (hw : y ∈ logFrameLocus D w)
    (ha : ∀ i, ActionNear C C' y (A i)) :
    C.toMod.HomRegAt (C'.toMod.tensor Ω) y (assemble hD C C' w A) := by
  have hn : ∀ᶠ z in 𝓝 y, ∀ i, ActionNear C C' z (A i) := eventually_all.mpr fun i ↦ (ha i).eventually
  filter_upwards [(isOpen_logFrameLocus hD w).mem_nhds hw, hn] with z hz h s hs
  have hr := (C'.toMod.tensor Ω).regAt_sum (I := Finset.univ) fun i _ ↦
    ModSh.regAt_tmul ((h i).homRegAt.regAt hs) (logCoframeRaw_regOn hD w i hz)
  apply hr.congr
  filter_upwards with x
  rw [Finset.sum_apply, assemble_apply]
  rfl

/-- This computes a contraction on an arbitrary source germ, not only on
a chosen set of generators. -/
theorem assemble_value (p : OffOn D U) (hw : p.val.val ∈ logFrameLocus D w)
    (ha : ∀ i, ActionNear C C' p.val.val (A i)) (v : C.toMod p.val.val) (u : Tg p.val.val) :
    C'.tensorValue (M := Ω) p (logFibre hD p.val.property u) (assemble hD C C' w A p.val.val v) =
      read w A p (C.offValue p v) u := by
  rw [assemble_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorValue_tmul (C := C') (M := Ω), logFibre_apply hD p.val.property hw,
    (ha i).localMap_eq, (ha i).stalkMap_offValue p]

/-- Compare only on the finitely many axes of the first chart and only on
`valueSpace`. No matrix of holomorphic transition germs, agreement on
boundary stalks, or freeness of either filtered module is assumed. -/
theorem overlap_of_axes (hw : y ∈ logFrameLocus D w) (hs : y ∈ logFrameLocus D s)
    (ha : ∀ i, ActionNear C C' y (A i)) (hb : ∀ j, ActionNear C C' y (B j))
    (he : ∀ᶠ (p : OffOn D U) in punctOn D y U, ∀ v ∈ C.valueSpace p, ∀ i,
      A i p v = read s B p v (logAxis w p.val.val i)) :
    assemble hD C C' w A y = assemble hD C C' s B y := by
  apply homRegAt_tensor_ext_off (C := C) (C' := C') (logPull_vb hD)
    (assemble_homRegAt hD hw ha) (assemble_homRegAt hD hs hb)
  have ht := (punct_nhds D y).comp (punctOn_val D y U)
  have h1 : ∀ᶠ z in 𝓝 y, ∀ i, ActionNear C C' z (A i) := eventually_all.mpr fun i ↦ (ha i).eventually
  have h2 : ∀ᶠ z in 𝓝 y, ∀ j, ActionNear C C' z (B j) := eventually_all.mpr fun j ↦ (hb j).eventually
  filter_upwards [he, ht.eventually ((isOpen_logFrameLocus hD w).mem_nhds hw),
    ht.eventually ((isOpen_logFrameLocus hD s).mem_nhds hs), ht.eventually h1, ht.eventually h2]
    with p hp hpw hps hpa hpb v d
  obtain ⟨u, rfl⟩ := logFibre_surjective hD p.val.property d
  rw [assemble_value hD p hpw hpa, assemble_value hD p hps hpb]
  exact LinearMap.congr_fun (read_eq_of_axes hD (w := w) (A := A) (p := p) hpw (C.offValue p v)
    (read s B p (C.offValue p v)) (hp _ (C.offValue_mem p v))) u

variable {θ ψ : (p : OffOn D U) → Tg p.val.val →ₗ[ℂ] E →ₗ[ℂ] F}

/-- A presentation near one point. The operator may be computed in any
marking: only its restriction to genuine values has to be right. -/
def RepresentsAt (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (θ : (p : OffOn D U) → Tg p.val.val →ₗ[ℂ] E →ₗ[ℂ] F)
    (w : Fin n → Y.X.Raw) (A : Fin n → OffOn D U → E →ₗ[ℂ] F) (y : Y.ratPt) : Prop :=
  y ∈ logFrameLocus D w ∧ (∀ i, ActionNear C C' y (A i)) ∧
    ∀ᶠ (p : OffOn D U) in punctOn D y U, ∀ v ∈ C.valueSpace p, ∀ i,
      A i p v = θ p (logAxis w p.val.val i) v

open private punct_near from DengFilteredAction in
include hD in
theorem RepresentsAt.eventually (ha : RepresentsAt C C' θ w A y) :
    ∀ᶠ z in 𝓝 y, RepresentsAt C C' θ w A z := by
  have hn : ∀ᶠ z in 𝓝 y, ∀ i, ActionNear C C' z (A i) :=
    eventually_all.mpr fun i ↦ (ha.2.1 i).eventually
  exact ((isOpen_logFrameLocus hD w).eventually_mem ha.1).and (hn.and (punct_near ha.2.2))

/-- Two possibly different tangent actions may be compared before taking
any extensions. The equality need only hold on the moving value spaces. -/
theorem RepresentsAt.overlap (ha : RepresentsAt C C' θ w A y) (hb : RepresentsAt C C' ψ s B y)
    (he : ∀ᶠ (p : OffOn D U) in punctOn D y U, ∀ v ∈ C.valueSpace p, ∀ u, θ p u v = ψ p u v) :
    assemble hD C C' w A y = assemble hD C C' s B y := by
  refine overlap_of_axes hD ha.1 hb.1 ha.2.1 hb.2.1 ?_
  have ht := (punct_nhds D y).comp (punctOn_val D y U)
  filter_upwards [ha.2.2, hb.2.2, he, ht.eventually ((isOpen_logFrameLocus hD s).mem_nhds hb.1)]
    with p hpa hpb hp hs v hv i
  have eq := read_eq_of_axes hD (p := p) (w := s) (A := B) hs v ((ψ p).flip v) (hpb v hv)
  rw [eq]
  exact (hpa v hv i).trans (hp v hv _)

theorem RepresentsAt.value (p : OffOn D U) (ha : RepresentsAt C C' θ w A p.val.val)
    (v : C.toMod p.val.val) (u : Tg p.val.val) :
    C'.tensorValue (M := Ω) p (logFibre hD p.val.property u) (assemble hD C C' w A p.val.val v) =
      θ p u (C.offValue p v) := by
  have he := ha.2.2
  rw [punctOn_eq_nhds_off] at he
  have eq := read_eq_of_axes hD (p := p) (w := w) (A := A) ha.1 (C.offValue p v)
    ((θ p).flip (C.offValue p v)) (he.self_of_nhds _ (C.offValue_mem p v))
  rw [assemble_value hD p ha.1 ha.2.1, eq]
  rfl

/-- One logarithmic coframe at each centre suffices. There is no chosen
open cover, transition law, or compatibility of boundary germs in this input. -/
def LocallyActs (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (θ : (p : OffOn D U) → Tg p.val.val →ₗ[ℂ] E →ₗ[ℂ] F) : Prop :=
  ∀ y, ∃ (n : ℕ) (w : Fin n → Y.X.Raw) (A : Fin n → OffOn D U → E →ₗ[ℂ] F),
    RepresentsAt C C' θ w A y

namespace LocallyActs

/-- Direct input for an intrinsic operator such as `readingHiggs`. The only
analytic obligations are the individual `ActionNear` proofs at the centre. -/
theorem of_axes (ha : ∀ y : Y.ratPt, ∃ (n : ℕ) (w : Fin n → Y.X.Raw), y ∈ logFrameLocus D w ∧
    ∀ i, ActionNear C C' y (fun p ↦ θ p (logAxis w p.val.val i))) : LocallyActs C C' θ := by
  intro y
  obtain ⟨n, w, hw, h⟩ := ha y
  exact ⟨n, w, fun i p ↦ θ p (logAxis w p.val.val i), hw, h, Eventually.of_forall fun _ _ _ _ ↦ rfl⟩

/-- Use *all* valid presentations as charts, so the chart formula applies
also to a new presentation not used to prove local existence. -/
def toLocalArrow (h : LocallyActs C C' θ) : LocalArrow C.toMod (C'.toMod.tensor Ω) where
  Index := Σ n : ℕ, (Fin n → Y.X.Raw) × (Fin n → OffOn D U → E →ₗ[ℂ] F)
  U i := {y | RepresentsAt C C' θ i.2.1 i.2.2 y}
  isOpen _ := isOpen_iff_mem_nhds.mpr fun _ hy ↦ RepresentsAt.eventually hD hy
  cover y := by
    obtain ⟨n, w, A, ha⟩ := h y
    exact ⟨⟨n,w,A⟩, ha⟩
  map i := assemble hD C C' i.2.1 i.2.2
  hol _ _ hy _ hv := (assemble_homRegAt hD hy.1 hy.2.1).regAt hv
  overlap _ _ _ ha hb := RepresentsAt.overlap hD ha hb (Eventually.of_forall fun _ _ _ _ ↦ rfl)

theorem glue_eq (h : LocallyActs C C' θ) (ha : RepresentsAt C C' θ w A y) :
    (h.toLocalArrow hD).glue y = assemble hD C C' w A y :=
  (h.toLocalArrow hD).glue_eq ⟨n,w,A⟩ y ha

theorem glue_value (h : LocallyActs C C' θ) (p : OffOn D U) (v : C.toMod p.val.val) (u : Tg p.val.val) :
    C'.tensorValue (M := Ω) p (logFibre hD p.val.property u) ((h.toLocalArrow hD).glue p.val.val v) =
      θ p u (C.offValue p v) := by
  obtain ⟨n, w, A, ha⟩ := h p.val.val
  rw [h.glue_eq hD ha]
  exact ha.value hD p v u

/-- The actual sheaf homomorphism with the prescribed tangent readings is
unique, even among morphisms not constructed by a coframe formula. -/
theorem existsUnique_hom (h : LocallyActs C C' θ) :
    ∃! f : C.toMod.Hom (C'.toMod.tensor Ω), ∀ (p : OffOn D U) (v : C.toMod p.val.val) (u : Tg p.val.val),
      C'.tensorValue (M := Ω) p (logFibre hD p.val.property u) (f p.val.val v) = θ p u (C.offValue p v) := by
  refine ⟨(h.toLocalArrow hD).glue, h.glue_value hD, ?_⟩
  intro g hg
  apply hom_tensor_ext_off (C := C) (C' := C') (logPull_vb hD)
  intro p v d
  obtain ⟨u, rfl⟩ := logFibre_surjective hD p.val.property d
  exact (hg p v u).trans (h.glue_value hD p v u).symm

/-- Independence of the atlas and even of how the action has been extended
outside the actual spaces of values. -/
theorem glue_congr (h : LocallyActs C C' θ) (h' : LocallyActs C C' ψ)
    (he : ∀ p, ∀ v ∈ C.valueSpace p, ∀ u, θ p u v = ψ p u v) :
    (h.toLocalArrow hD).glue = (h'.toLocalArrow hD).glue := by
  apply hom_tensor_ext_off (C := C) (C' := C') (logPull_vb hD)
  intro p v d
  obtain ⟨u, rfl⟩ := logFibre_surjective hD p.val.property d
  rw [h.glue_value hD, h'.glue_value hD]
  exact he p _ (C.offValue_mem p v) u

section Algebraic
variable (P : Realization C.toMod) (Q : Realization C'.toMod)
local notation "Ω₀" => logCotangent Y.π D
local notation "β" => Q.u.tensor (RingSh.Map.unitMod (Y.π.anHolMap cxPt) (Ω₀))

/-- Characterize the descent square by interior tangent readings on
*algebraic* stalks. No comparison of analytic boundary germs is required:
base change generates the source stalk, and interior contractions separate
regular tensor-valued morphisms. -/
theorem baseChange_eq_glue_iff (h : LocallyActs C C' θ) (j : P.alg.Hom (Q.alg.tensor Ω₀)) :
    P.bc.baseChange (β) j = (h.toLocalArrow hD).glue ↔
      ∀ (p : OffOn D U) (v : P.alg p.val.val.val.support) (u : Tg p.val.val),
        BlockRead.read (β) p.val.val (C'.tensorValue (M := Ω) p (logFibre hD p.val.property u))
          (j p.val.val.val.support v) = θ p u (BlockRead.read P.u p.val.val (C.offLinear p) v) := by
  have eq (p : OffOn D U) (v : P.alg p.val.val.val.support) (u : Tg p.val.val) :
      BlockRead.read (β) p.val.val (C'.tensorValue (M := Ω) p (logFibre hD p.val.property u))
          (j p.val.val.val.support v) =
        C'.tensorValue (M := Ω) p (logFibre hD p.val.property u)
          ((P.bc.baseChange (β) j) p.val.val (P.u p.val.val v)) := by
    rw [P.bc.baseChange_apply]
    rfl
  constructor
  · intro hj p v u
    rw [eq, hj, h.glue_value hD]
    rfl
  · intro hj
    apply hom_tensor_ext_off (C := C) (C' := C') (logPull_vb hD)
    intro p v d
    obtain ⟨u, rfl⟩ := logFibre_surjective hD p.val.property d
    let a := C'.tensorValue (M := Ω) p (logFibre hD p.val.property u)
    have e : a.comp ((P.bc.baseChange (β) j) p.val.val) = a.comp ((h.toLocalArrow hD).glue p.val.val) := by
      apply (P.bc p.val.val).ext
      intro x
      exact (eq p x u).symm.trans ((hj p x u).trans (h.glue_value hD p (P.u p.val.val x) u).symm)
    exact LinearMap.congr_fun e v

/-- With realizations of the two filtered blocks, there is a unique
algebraic log arrow with the given ordinary tangent values. -/
theorem existsUnique_algHom (h : LocallyActs C C' θ) :
    ∃! j : P.alg.Hom (Q.alg.tensor Ω₀),
      ∀ (p : OffOn D U) (v : P.alg p.val.val.val.support) (u : Tg p.val.val),
        BlockRead.read (β) p.val.val (C'.tensorValue (M := Ω) p (logFibre hD p.val.property u))
          (j p.val.val.val.support v) = θ p u (BlockRead.read P.u p.val.val (C.offLinear p) v) := by
  obtain ⟨j, hj, hu⟩ := LocalArrow.descend P Q (logCotangent_vb hD) (h.toLocalArrow hD)
  exact ⟨j, (h.baseChange_eq_glue_iff hD P Q j).mp hj,
    fun k hk ↦ hu k ((h.baseChange_eq_glue_iff hD P Q k).mpr hk)⟩

end Algebraic
end LocallyActs
end Coframe
end Positive.Active.Deng.FilteredReadings
end
