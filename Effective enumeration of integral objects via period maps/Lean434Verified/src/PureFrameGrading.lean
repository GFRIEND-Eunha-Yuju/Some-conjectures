import PeriodDomainInput
import SelectedFrame

/-!
# Hodge structures on the actual centralizer frames of §§4.1–4.3

Work with `FrameCover` on an arbitrary atlas. Its point `z` reads the same
real reference space `N` in every chart through the projection of `z`.
The complexified coordinates below use the stabilizer of the entire chart.
-/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Q478.Twelve Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open Q478.Twelve.CentralPolarization
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Positive.TransportAdapter Positive.HodgeAdapter
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.PureFrameGrading
attribute [local instance] discreteGL discreteGL_spec
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup N] [Module ℝ N]
  [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

section Complexification
variable {Y A : Type} [MulAction G Y] (G) (q : A → Y)

def stabilizerOps : Set (End ℂ V) :=
  (fun g : G ↦ (rho b g).toLinearMap) '' chartFixers G q

variable {G q} (a : N ≃ₗ[ℝ] fibre ℝ W G q)

/-- The complex-linear operator read from a real vector in the given frame. -/
def readReal : N →ₗ[ℝ] commutant (stabilizerOps G b q) where
  toFun v := ⟨extend b (a v).val, by
    rintro _ ⟨g, hg, rfl⟩
    apply ext_real b
    intro w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in, extend_in]
    exact congrArg (realIn b) ((a v).property g hg w)⟩
  map_add' v w := by
    apply Subtype.ext
    change extend b (a (v+w)).val = extend b (a v).val + extend b (a w).val
    rw [map_add]
    apply ext_real b
    intro x
    simp only [LinearMap.add_apply, extend_in, Subalgebra.coe_add, map_add]
  map_smul' c v := by
    apply Subtype.ext
    change extend b (a (c • v)).val = c • extend b (a v).val
    rw [map_smul]
    apply ext_real b
    intro x
    simp only [LinearMap.smul_apply, extend_in, Subalgebra.coe_smul, map_smul]

private theorem splitN (z : ℂ ⊗[ℝ] N) : ∃ v w : N, z = 1 ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨v,w,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨v+c,w+d,by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
  | tmul z v =>
    refine ⟨z.re • v,z.im • v,?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    simp [Complex.real_smul, Complex.re_add_im]

/-- Complexification commutes with taking the commutant for this representation.
No finiteness of the stabilizer or of the indexing set is needed. -/
def read : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] commutant (stabilizerOps G b q) :=
  LinearEquiv.ofBijective ((readReal b a).liftBaseChange ℂ) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨v,w,rfl⟩ := splitN z
      rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul] at hz
      have h (x : W) : realIn b ((a v).val x) + Complex.I • realIn b ((a w).val x) = 0 := by
        rw [← extend_in, ← extend_in]
        exact DFunLike.congr_fun (congrArg Subtype.val hz) (realIn b x)
      have hv : v = 0 := a.injective (by
        rw [map_zero]
        exact Subtype.ext (LinearMap.ext fun x ↦
          (parts b _ _).1.symm.trans ((congrArg (realPart b) (h x)).trans (map_zero _))))
      have hw : w = 0 := a.injective (by
        rw [map_zero]
        exact Subtype.ext (LinearMap.ext fun x ↦
          (parts b _ _).2.symm.trans ((congrArg (imagPart b) (h x)).trans (map_zero _))))
      simp [hv,hw]
    · intro T
      have hc (g : G) (hg : g ∈ chartFixers G q) (x : W) :
          T.val (realIn b (g • x)) = rho b g (T.val (realIn b x)) := by
        have h := DFunLike.congr_fun (T.property _ ⟨g,hg,rfl⟩) (realIn b x)
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in] using h
      have hp (g : G) (x : V) : realPart b (rho b g x) = g • realPart b x ∧
          imagPart b (rho b g x) = g • imagPart b x := by
        have h := congrArg (rho b g) (split b x)
        rw [map_add, map_smul, rho_in, rho_in] at h
        rw [← h]
        exact parts b _ _
      let v : fibre ℝ W G q := ⟨(realPart b).comp ((T.val.restrictScalars ℝ).comp (realIn b)),
        fun g hg x ↦ (congrArg (realPart b) (hc g hg x)).trans (hp g _).1⟩
      let w : fibre ℝ W G q := ⟨(imagPart b).comp ((T.val.restrictScalars ℝ).comp (realIn b)),
        fun g hg x ↦ (congrArg (imagPart b) (hc g hg x)).trans (hp g _).2⟩
      refine ⟨1 ⊗ₜ[ℝ] a.symm v + Complex.I ⊗ₜ[ℝ] a.symm w, ?_⟩
      rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
      apply Subtype.ext
      change extend b (a (a.symm v)).val + Complex.I • extend b (a (a.symm w)).val = T.val
      rw [a.apply_symm_apply, a.apply_symm_apply]
      apply ext_real b
      intro x
      rw [LinearMap.add_apply, LinearMap.smul_apply, extend_in, extend_in]
      exact split b _)

theorem read_tmul (c : ℂ) (v : N) :
    (read b a (c ⊗ₜ[ℝ] v)).val = c • extend b (a v).val := by
  rw [read, LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul]
  rfl

theorem read_bar (u : ℂ ⊗[ℝ] N) (v : V) :
    (read b a (bar _ u)).val (sigma b v) = sigma b ((read b a u).val v) := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hu, hw]
  | tmul c u =>
    rw [bar_tmul, read_tmul, read_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
      sigma_smul, sigma_extend]

end Complexification

variable {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m)

/-- Reality and equivariance conditions on the original flags and form,
before passing to the centralizer of each chart. -/
structure Compatible (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (U : I → Set X) (q : I → X → Flag M) : Prop where
  realForm : ∃ c : ℂ, ∀ u v, M.h (sigma b u) (sigma b v) = c * conj (M.h u v)
  iso : ∀ (g : G) u v, M.h (rho b g u) (rho b g v) = M.h u v
  change : ∀ (g : G) (F : Flag M) p v, rho b g v ∈ (g • F).grade p ↔ v ∈ F.grade p
  reality : ∃ n : ℤ, ∀ i x, x ∈ U i → ∀ p v, v ∈ (q i x).grade p →
    sigma b v ∈ (q i x).grade (n-p)

/-- Scalar extension of the precise real frame used by the covering. -/
abbrev coord (i : I) (z : C.Z.TotalSpace) := read b (Charts.readFrame C.F C.Z i z)

theorem coord_change (i j : I) (r : A) (hi : s r ∈ U i) (hj : t r ∈ U j)
    (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z) {g : G}
    (hg : ∀ᶠ y in 𝓝 r, g • q i (s y) = q j (t y)) (w : ℂ ⊗[ℝ] N) :
    (coord b C j (C.act r z) w).val = (rho b g).conj (coord b C i z w).val := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hu, hv]
  | tmul c u =>
    unfold coord
    rw [read_tmul,read_tmul,C.read_conjugate i j r hi hj z hz hg, map_smul]
    congr 1
    apply LinearMap.ext
    intro v
    obtain ⟨v,rfl⟩ := (rho b g).surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    suffices h : (extend b (conjugateLinear g (Charts.readFrame C.F C.Z i z u).val)).comp
        (rho b g).toLinearMap = (rho b g).toLinearMap.comp
          (extend b (Charts.readFrame C.F C.Z i z u).val) from DFunLike.congr_fun h v
    apply ext_real b
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in, extend_in]
    change realIn b (g • (Charts.readFrame C.F C.Z i z u).val (g⁻¹ • g • v)) = _
    rw [inv_smul_smul]

/-- The inverse on the right is forced by the deck convention for frames. -/
theorem coord_deck (i : I) (z : C.Z.TotalSpace) (d : N ≃ₗ[ℝ] N) (w : ℂ ⊗[ℝ] N) :
    coord b C i (retDeck C.Z d z) (LinearEquiv.baseChange ℝ ℂ N N d w) =
      coord b C i z w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul c u =>
    apply Subtype.ext
    unfold coord
    rw [LinearEquiv.baseChange_tmul, read_tmul, read_tmul, C.read_deck]
    change c • extend b (Charts.readFrame C.F C.Z i z (d.symm (d u))).val = _
    rw [d.symm_apply_apply]

private theorem index_mem (z : C.Z.TotalSpace) : C.Z.proj z ∈ U (C.Z.indexAt (C.Z.proj z)) := by
  have h := C.Z.mem_baseSet_at (C.Z.proj z)
  rw [C.base] at h
  exact h

variable [FiniteDimensional ℂ V]

def formAt (i : I) (z : C.Z.TotalSpace) := centralForm M (coord b C i z)

def form (z : C.Z.TotalSpace) := formAt b C (C.Z.indexAt (C.Z.proj z)) z

namespace Compatible
variable {b} (H : Compatible b G U q)

include H in
omit [TopologicalSpace X] in
theorem preserves (i : I) (x : X) (hx : x ∈ U i) :
    ∀ a ∈ stabilizerOps G b ((U i).domRestrict (q i)), ∀ p v,
      v ∈ (grading (q i x)).piece p → a v ∈ (grading (q i x)).piece p := by
  rintro _ ⟨g,hg,rfl⟩ p v hv
  have h : g • q i x = q i x := hg ⟨x,hx⟩
  have he := H.change g (q i x) p v
  rw [h] at he
  exact he.mpr hv

/-- Grading on the complexification of the reference fibre, in chart `i`. -/
def gradingAt (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i) :=
  PeriodHodge.pullGrading (coord b C i z)
    ((grading (q i (C.Z.proj z))).centralGrading (H.preserves i _ hz))

def frameGrading (z : C.Z.TotalSpace) : HodgeGrading ℂ (ℂ ⊗[ℝ] N) :=
  H.gradingAt C _ z (index_mem C z)

include H in
theorem polarizes (z : C.Z.TotalSpace) : Polarizes (form b C z) (H.frameGrading C z) :=
  central_polarizes _ _ (H.preserves _ _ (index_mem C z))

theorem mem_piece_at (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i)
    (k : ℤ) (w : ℂ ⊗[ℝ] N) :
    w ∈ (H.gradingAt C i z hz).piece k ↔ ∀ p v, v ∈ (q i (C.Z.proj z)).grade p →
      (coord b C i z w).val v ∈ (q i (C.Z.proj z)).grade (p+k) := Iff.rfl

private theorem pull_step {B D : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup D] [Module ℂ D]
    (a : B ≃ₗ[ℂ] D) (F : HodgeGrading ℂ D) (k : ℤ) :
    (PeriodHodge.pullGrading a F).step k = (F.step k).comap a.toLinearMap := by
  let L := PeriodHodge.pullGrading a F
  apply le_antisymm
  · exact iSup₂_le fun j hj w hw ↦ F.piece_le_step hj hw
  · have h : F.step k ≤ (L.step k).comap a.symm.toLinearMap := by
      refine iSup₂_le fun j hj w hw ↦ L.piece_le_step hj ?_
      change a (a.symm w) ∈ F.piece j
      rwa [a.apply_symm_apply]
    intro w hw
    have he : a.symm (a w) ∈ L.step k := h hw
    rwa [a.symm_apply_apply] at he

theorem mem_step_at (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i)
    (k : ℤ) (w : ℂ ⊗[ℝ] N) :
    w ∈ (H.gradingAt C i z hz).step k ↔ ∀ p v, v ∈ (q i (C.Z.proj z)).fil p →
      (coord b C i z w).val v ∈ (q i (C.Z.proj z)).fil (p+k) := by
  rw [gradingAt, pull_step, centralGrading_step, grading_step]
  rfl

private theorem eq_of_pieces {B : Type} [AddCommGroup B] [Module ℂ B]
    {F D : HodgeGrading ℂ B} (h : ∀ k v, v ∈ F.piece k ↔ v ∈ D.piece k) : F = D := by
  have hp : F.piece = D.piece := funext fun k ↦ Submodule.ext (h k)
  have hd : F.degree = D.degree := F.ext_on_pieces fun k v hv ↦
    (F.homogeneous k v hv).trans (D.homogeneous k v ((h k v).mp hv)).symm
  cases F
  cases D
  congr

/-- A lifted arrow identifies both the entire grading and the Hermitian form.
This applies to every choice of source and target chart. -/
theorem along_arrow (i j : I) (r : A) (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z)
    (hi : C.Z.proj z ∈ U i) (hj : C.Z.proj (C.act r z) ∈ U j) :
    H.gradingAt C j (C.act r z) hj = H.gradingAt C i z hi ∧
    formAt b C j (C.act r z) = formAt b C i z := by
  have ht : C.Z.proj (C.act r z) = t r := C.laws.target r z hz
  have his : s r ∈ U i := hz.symm ▸ hi
  have hjt : t r ∈ U j := ht ▸ hj
  obtain ⟨g,hg⟩ := C.charts.change i j r his hjt
  have hc := coord_change b C i j r his hjt z hz hg
  constructor
  · apply eq_of_pieces
    intro k w
    rw [mem_piece_at, mem_piece_at, ht, ← hz, hc w, ← hg.self_of_nhds]
    constructor
    · intro hw p v hv
      apply (H.change g _ (p+k) _).mp
      have h := hw p _ ((H.change g _ p v).mpr hv)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h
      exact h
    · intro hw p v hv
      obtain ⟨u,rfl⟩ := (rho b g).surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact (H.change g _ (p+k) _).mpr (hw p u ((H.change g _ p u).mp hv))
  · apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change pair M (coord b C j (C.act r z) v).val (coord b C j (C.act r z) w).val = _
    rw [hc,hc]
    exact pair_conj (M := M) (N := M) _ (H.iso g) _ _

/-- Independence of the chart at the same point of the frame bundle. -/
theorem in_chart (z : C.Z.TotalSpace) (i : I) (hi : C.Z.proj z ∈ U i) :
    H.frameGrading C z = H.gradingAt C i z hi ∧ form b C z = formAt b C i z := by
  have hu : C.act (e (C.Z.proj z)) z = z := C.laws.unit z
  have h := H.along_arrow C i (C.Z.indexAt (C.Z.proj z)) (e (C.Z.proj z)) z
    (C.es _) hi
  rw [hu] at h
  exact h (index_mem C z)

theorem arrow (r : A) (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z) :
    H.frameGrading C (C.act r z) = H.frameGrading C z ∧ form b C (C.act r z) = form b C z :=
  H.along_arrow C _ _ r z hz (index_mem C z) (index_mem C _)

/-- Operational test on the actual Hodge summands in any chart. -/
theorem mem_piece (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i)
    (k : ℤ) (w : ℂ ⊗[ℝ] N) :
    w ∈ (H.frameGrading C z).piece k ↔ ∀ p v, v ∈ (q i (C.Z.proj z)).grade p →
      (coord b C i z w).val v ∈ (q i (C.Z.proj z)).grade (p+k) := by
  rw [(H.in_chart C z i hz).1, mem_piece_at]

/-- The filtration really is the endomorphism filtration restricted to the
complexification of the chosen real centralizer. -/
theorem mem_step (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i)
    (k : ℤ) (w : ℂ ⊗[ℝ] N) :
    w ∈ (H.frameGrading C z).step k ↔ ∀ p v, v ∈ (q i (C.Z.proj z)).fil p →
      (coord b C i z w).val v ∈ (q i (C.Z.proj z)).fil (p+k) := by
  rw [(H.in_chart C z i hz).1, mem_step_at]

/-- Weight zero for the actual reference fibre, irrespective of the weight
of the period domain. -/
theorem bar_piece (z : C.Z.TotalSpace) (d : ℤ) (w : ℂ ⊗[ℝ] N) :
    bar _ w ∈ (H.frameGrading C z).piece (-d) ↔ w ∈ (H.frameGrading C z).piece d := by
  obtain ⟨n,hr⟩ := H.reality
  have h (k : ℤ) (u : ℂ ⊗[ℝ] N) (hu : u ∈ (H.frameGrading C z).piece k) :
      bar _ u ∈ (H.frameGrading C z).piece (-k) := by
    rw [H.mem_piece C _ z (index_mem C z)] at hu ⊢
    intro p v hv
    have hc := hr _ _ (index_mem C z)
    have ht := hc _ _ (hu _ _ (hc p v hv))
    unfold coord at ht ⊢
    rw [← read_bar, sigma_sigma, show n - (n - p + k) = p + -k by omega] at ht
    exact ht
  exact ⟨fun hw ↦ by simpa using h (-d) _ hw, h d w⟩

include H in
theorem form_real (z : C.Z.TotalSpace) (u v : N) :
    conj (form b C z (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v)) = form b C z (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v) := by
  let := finiteDimensional_real b
  obtain ⟨c,hc⟩ := H.realForm
  let i := C.Z.indexAt (C.Z.proj z)
  change conj (pair M (coord b C i z _).val (coord b C i z _).val) =
    pair M (coord b C i z _).val (coord b C i z _).val
  unfold coord
  rw [read_tmul, read_tmul, one_smul, one_smul]
  exact pair_real b hc _ _

end Compatible
end Positive.Active.PureFrameGrading
end
