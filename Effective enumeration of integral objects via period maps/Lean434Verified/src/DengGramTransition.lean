import DengSatSingular
import DengAnalyticLine
import DengWeightRestrict
import HiggsGeneralGlue

/-! # The Gram cover of an analytic bundle with a punctured fibre metric

Use actual sections of a module over `HolSheaf`, not a matrix cocycle. The
same residue of the change of basis acts on the columns and, by taking its
determinant, on the dual top exterior power. For a subquotient of a glued
zero-weight lattice, take the Hilbert quotient by the span of the evaluated
kernel. Local lifts of germs then control every entry, with no metric bound
on the chosen frames. The punctured realization may be degenerate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped ComplexConjugate
namespace Positive.Active.Deng.SatSingular.GramTransition
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatPositive Kahler
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {Z : SchFT ℂ} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} {r : ℕ} {ι : Type}
    {y : Z.ratPt} {D : Set Z.X} {L : Z.X.Line}
local notation "ℛ" => HolSheaf Z.ratPt

abbrev residue (y : Z.ratPt) : (HolSheaf Z.ratPt) y →+* ℂ :=
  (HolRing.value (A := HolOs y)).toRingHom

/-- A stalk expansion of a regular section persists with actual regular
coefficients. No independence is required here. -/
theorem expand_regular {s : B.Raw} {v : Fin r → B.Raw} (hs : B.RegAt y s)
    (hv : ∀ k, B.RegAt y (v k)) {c : Fin r → ℛ y}
    (he : ∑ k, c k • v k y = s y) :
    ∃ a : Fin r → (ℛ).Raw, (∀ k, (ℛ).RegAt y (a k)) ∧ (∀ k, a k y = c k) ∧
      ∀ᶠ z in 𝓝 y, ∑ k, a k z • v k z = s z := by
  choose a ha ea using fun k ↦ (ℛ).exists_regAt (c k)
  refine ⟨a, ha, ea, ?_⟩
  have ht := B.regAt_sum (I := Finset.univ) (s := fun k ↦ a k • v k)
    (fun k _ ↦ (ha k).smul (hv k))
  have eq : (∑ k, a k • v k) y = s y := by
    simpa only [Finset.sum_apply, Pi.smul_apply', ea] using he
  filter_upwards [ht.eventuallyEq hs eq] with z hz
  simpa only [Finset.sum_apply, Pi.smul_apply'] using hz

/-- Raw analytic sections which are bases on their respective open sets.
There is no change-of-basis field. -/
structure Atlas (B : ModSh.{0,0,0} (HolSheaf Z.ratPt)) (r : ℕ) (ι : Type) where
  region : ι → Set Z.ratPt
  opened : ∀ i, IsOpen (region i)
  cover : ∀ y, ∃ i, y ∈ region i
  sec : ι → Fin r → B.Raw
  regular : ∀ i k, B.RegOn (region i) (sec i k)
  bases : ∀ i y, y ∈ region i → ∃ b : Basis (Fin r) (ℛ y) (B y), ∀ k, b k = sec i k y

namespace Atlas

/-- In particular no atlas is additional input for a bundle of known rank. -/
theorem exists_of_rank (hb : B.VBOfRank r) : Nonempty (Atlas B r Z.ratPt) := by
  have h (y : Z.ratPt) : ∃ U, IsOpen U ∧ y ∈ U ∧ B.FreeOn U (Fin r) := by
    obtain ⟨W, hw, h⟩ := hb y
    obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp hw
    exact ⟨U, ho, hy, h.mono hu⟩
  choose U ho hy hu using h
  choose v hv bv using fun y ↦ ModSh.freeOn_iff_basis.mp (hu y)
  exact ⟨⟨U, ho, fun y ↦ ⟨y, hy y⟩, v, hv, bv⟩⟩

variable (C : Atlas B r ι) {i j : ι}

include C in
theorem rank : B.VBOfRank r := by
  intro z
  obtain ⟨i, hi⟩ := C.cover z
  exact ⟨C.region i, (C.opened i).mem_nhds hi,
    ModSh.freeOn_iff_basis.mpr ⟨C.sec i, C.regular i, C.bases i⟩⟩

open scoped Classical in
def basis (i : ι) (z : Z.ratPt) : Basis (Fin r) (ℛ z) (B z) :=
  if h : z ∈ C.region i then (C.bases i z h).choose else (C.rank.exists_basis z).some

theorem basis_eq (hi : y ∈ C.region i) (k : Fin r) : C.basis i y k = C.sec i k y := by
  rw [basis, dite_eq_left hi]
  exact (C.bases i y hi).choose_spec k

/-- Column `k` gives the coordinates of the `k`-th section of `j` in frame `i`. -/
def change (i j : ι) (z : Z.ratPt) : Matrix (Fin r) (Fin r) ℂ :=
  (residue z).mapMatrix ((C.basis i z).toMatrix (fun k ↦ C.sec j k z))

theorem change_apply (i j : ι) (z : Z.ratPt) (l k : Fin r) :
    C.change i j z l k = residue z ((C.basis i z).repr (C.sec j k z) l) := rfl

/-- Holomorphicity of each entry is a consequence of being a frame of the
sheaf. The germ, not just the central value, recovers the stalk coordinate. -/
theorem change_germ (hi : y ∈ C.region i) (hj : y ∈ C.region j) (l k : Fin r) :
    HolAt (fun z ↦ C.change i j z l k) y ∧
    holGerm y (fun z ↦ C.change i j z l k) = (C.basis i y).repr (C.sec j k y) l := by
  have he := (C.basis i y).sum_repr (C.sec j k y)
  conv_lhs at he => arg 2; ext t; rw [C.basis_eq hi t]
  obtain ⟨a,ha,ea,h⟩ := expand_regular (C.regular j k hj) (fun t ↦ C.regular i t hi) he
  have heq : vals (a l) =ᶠ[𝓝 y] fun z ↦ C.change i j z l k := by
    filter_upwards [h, (C.opened i).eventually_mem hi] with z hz hz'
    rw [C.change_apply, ← hz]
    change residue z (a l z) = _
    apply congrArg (residue z)
    simp only [← C.basis_eq hz', map_sum, map_smul, Basis.repr_self]
    simp [Finsupp.single_apply]
  have hv := HolSheaf.regAt_values (ha l)
  exact ⟨hv.1.congr heq, (holGerm_congr heq.symm).trans (hv.2.trans (ea l))⟩

theorem change_hol_det (hi : y ∈ C.region i) (hj : y ∈ C.region j) :
    HolAt (fun z ↦ (C.change i j z).det) y := by
  simp only [Matrix.det_apply']
  exact RegAt.sum fun σ _ ↦ RegAt.mul regAt_const
    (RegAt.prod fun k _ ↦ (C.change_germ hi hj (σ k) k).1)

theorem change_self (hi : y ∈ C.region i) : C.change i i y = 1 := by
  rw [change, show (fun k ↦ C.sec i k y) = C.basis i y from
    funext fun k ↦ (C.basis_eq hi k).symm, Basis.toMatrix_self, map_one]

theorem change_cocycle (i : ι) (hj : y ∈ C.region j) (l : ι) :
    C.change i j y * C.change j l y = C.change i l y := by
  unfold change
  rw [← map_mul, show (fun k ↦ C.sec j k y) = C.basis j y from
    funext fun k ↦ (C.basis_eq hj k).symm, Basis.toMatrix_mul_toMatrix]

theorem change_det_ne (i : ι) (hj : y ∈ C.region j) : (C.change i j y).det ≠ 0 := by
  rw [change, ← RingHom.map_det, ← Basis.det_apply,
    show (fun k ↦ C.sec j k y) = C.basis j y from funext fun k ↦ (C.basis_eq hj k).symm]
  exact ((Basis.isUnit_det _ _).map (residue y)).ne_zero

section Determinant
variable (δ : (B.exterior r).Equiv (Z.holLine cxPt L).toMod)

def volumeSection (i : ι) : (ℛ).Raw := fun z ↦
  δ z (Wedge.wedge (ℛ z) r (fun k ↦ C.sec i k z))

theorem volume_regular (hi : y ∈ C.region i) :
    (Z.holLine cxPt L).RegAt y (C.volumeSection δ i) :=
  δ.toHom.regAt (B.regAt_wedge (v := C.sec i) fun k ↦ C.regular i k hi)

theorem volume_unit (hi : y ∈ C.region i) : IsUnit (C.volumeSection δ i y) := by
  let e : Wedge (ℛ y) r (B y) ≃ₗ[ℛ y] ℛ y := δ y
  obtain ⟨w,hw⟩ := e.surjective 1
  have h := congrArg e (Wedge.volume_smul (C.basis i y) w)
  rw [map_smul, hw, smul_eq_mul] at h
  apply isUnit_of_mul_isUnit_right (x := Wedge.volume (C.basis i y) w)
  change IsUnit (_ * e (Wedge.wedge (ℛ y) r (fun k ↦ C.sec i k y)))
  rw [show (fun k ↦ C.sec i k y) = C.basis i y from funext fun k ↦ (C.basis_eq hi k).symm, h]
  exact isUnit_one

def dualFrame (i : ι) : (HolSheaf Z.ratPt).Rawˣ :=
  (LineBundle.unitize (C.volumeSection δ i))⁻¹

theorem dual_regular (hi : y ∈ C.region i) :
    (frames (Z.holLine cxPt L⁻¹)).frame (vals (C.dualFrame δ i).val) y := by
  rw [map_inv]
  exact ⟨_, ((C.volume_regular δ hi).unitize (C.volume_unit δ hi)).inv, rfl⟩

/-- Exterior functoriality before passing to complex values. -/
theorem volume_change (hi : y ∈ C.region i) (j : ι) :
    C.volumeSection δ j y = (C.basis i y).det (fun k ↦ C.sec j k y) *
      C.volumeSection δ i y := by
  let e : Wedge (ℛ y) r (B y) ≃ₗ[ℛ y] ℛ y := δ y
  have h := congrArg e (Wedge.volume_smul (C.basis i y)
    (Wedge.wedge (ℛ y) r (fun k ↦ C.sec j k y)))
  rw [Wedge.volume_wedge, map_smul, smul_eq_mul,
    show ⇑(C.basis i y) = fun k ↦ C.sec i k y from funext (C.basis_eq hi)] at h
  exact h.symm

theorem dual_value (hi : y ∈ C.region i) :
    vals (C.dualFrame δ i).val y = (residue y (C.volumeSection δ i y))⁻¹ := by
  rw [dualFrame, vals_inv, Pi.inv_apply]
  exact congrArg (fun a ↦ (residue y a)⁻¹) (LineBundle.unitize_apply (C.volume_unit δ hi))

/-- The direction is that of the dual determinant line. -/
theorem dual_change (hi : y ∈ C.region i) (hj : y ∈ C.region j) :
    vals (C.dualFrame δ i).val y = (C.change i j y).det * vals (C.dualFrame δ j).val y := by
  rw [C.dual_value δ hi, C.dual_value δ hj, C.volume_change δ hi j, map_mul,
    Basis.det_apply, RingHom.map_det]
  change _ = _ * ((C.change i j y).det * _)⁻¹
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (C.change_det_ne i hj), one_mul]
end Determinant
end Atlas

/-- No prescribed determinant line or line frames are needed on a smooth
projective model. For a prescribed line use `Atlas.gramCover` with its
actual identification of the exterior sheaf instead. -/
theorem exists_determinant [Smooth Z.π] [IsProjective Z.π] (hb : B.VBOfRank r) :
    ∃ L : Z.X.Line, Nonempty ((B.exterior r).Equiv (Z.holLine cxPt L).toMod) := by
  have h (z : Z.ratPt) : (B.exterior r).FreeAt z Unit :=
    (hb.exterior_top z).reindex (Fintype.equivOfCardEq (by simp))
  obtain ⟨K, ⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr h
  obtain ⟨L, hL⟩ := AnalyticLine.algebraize Z K
  obtain ⟨f⟩ := LineBundle.isomorphic_iff_equiv.mp hL.symm
  exact ⟨L, ⟨e.symm.trans f⟩⟩

/-- The inner product is conjugate linear in its first argument. -/
theorem gram_mix {W : Type} [SeminormedAddCommGroup W] [InnerProductSpace ℂ W]
    {v w : Fin r → W} {P : Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ k, w k = ∑ l, P l k • v l) :
    Matrix.gram ℂ w = P.conjTranspose * Matrix.gram ℂ v * P := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, h,
    inner_sum, sum_inner, inner_smul_right, inner_smul_left, starRingEnd_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

variable {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]

/-- A pointwise semilinear realization of the bundle in metric fibres.
No metric, trivialization or continuity of the realization at the boundary. -/
abbrev Readout (B : ModSh.{0,0,0} (HolSheaf Z.ratPt)) (H : Off D → Type)
    [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)] :=
  (p : Off D) → B p.val →ₛₗ[residue p.val] H p

namespace Atlas
variable (C : Atlas B r ι) (J : Readout B H) {i j : ι}

def columns (i : ι) (p : Off D) (k : Fin r) : H p := J p (C.sec i k p.val)

theorem columns_change (j : ι) {p : Off D} (hi : p.val ∈ C.region i) (k : Fin r) :
    C.columns J j p k = ∑ l, C.change i j p.val l k • C.columns J i p l := by
  have h := congrArg (J p) ((C.basis i p.val).sum_repr (C.sec j k p.val))
  simp only [map_sum, map_smulₛₗ, C.basis_eq hi] at h
  exact h.symm

open scoped Classical in
def matrix (i : ι) (z : Z.ratPt) : Matrix (Fin r) (Fin r) ℂ :=
  if h : z.val.support ∉ D then Matrix.gram ℂ (C.columns J i ⟨z,h⟩) else 0

theorem matrix_off (i : ι) (p : Off D) :
    C.matrix J i p.val = Matrix.gram ℂ (C.columns J i p) := by
  rw [matrix, dite_eq_left p.property]

theorem matrix_change (hi : y ∈ C.region i) (j : ι) (hy : y.val.support ∉ D) :
    C.matrix J j y = (C.change i j y).conjTranspose * C.matrix J i y * C.change i j y := by
  let p : Off D := ⟨y,hy⟩
  rw [C.matrix_off J j p, C.matrix_off J i p]
  exact gram_mix (C.columns_change J j hi (p := p))

theorem det_change (hi : y ∈ C.region i) (j : ι) (hy : y.val.support ∉ D) :
    (C.matrix J j y).det = star (C.change i j y).det * (C.matrix J i y).det *
      (C.change i j y).det := by
  rw [C.matrix_change J hi j hy, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]

theorem norm_det_change (hi : y ∈ C.region i) (j : ι) (hy : y.val.support ∉ D) :
    ‖(C.matrix J j y).det‖ = ‖(C.change i j y).det‖ ^ 2 * ‖(C.matrix J i y).det‖ := by
  rw [C.det_change J hi j hy, norm_mul, norm_mul, norm_star]
  ring

variable (δ : (B.exterior r).Equiv (Z.holLine cxPt L).toMod)

/-- A Gram cover from the analytic bundle and its evaluation. There is no
hypothesis about a Gram matrix, a scalar cocycle, or any determinant. -/
def gramCover : GramCover D L⁻¹ r ι where
  region := C.region
  opened := C.opened
  cover := C.cover
  frame i := vals (C.dualFrame δ i).val
  regular _ _ hi := C.dual_regular δ hi
  mat := C.matrix J
  transition i j _ hi hj hy :=
    ⟨C.change i j _, C.dual_change δ hi hj, C.matrix_change J hi j hy⟩

theorem diagonal_eq (i : ι) (p : Off D) (k : Fin r) :
    ‖C.matrix J i p.val k k‖ = ‖J p (C.sec i k p.val)‖ ^ 2 := by
  rw [C.matrix_off, Matrix.gram_apply, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_norm]
  rfl
end Atlas

section Growth
variable {J : Readout B H} {U : Set Z.ratPt} {s : B.Raw}
    {κ : Type} {V : OffOn D U → Type} [∀ p, SeminormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
    {t : OffOn D U → κ → ℂ}

/-- A lift in the actual zero-weight stalk controls the realized section.
Only an eventual seminorm comparison on the punctured chart is necessary. -/
theorem slow_of_weight (a : Equation D y) (hu : U ∈ 𝓝 y)
    (ht : (↑t : Germ (punctOn D y U) (κ → ℂ)) ∈ weightStalk m y)
    (he : ∀ᶠ p in punctOn D y U, ‖J p.val (s p.val.val)‖ ≤ ‖m p (t p)‖) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (s p.val)‖) := by
  apply (Slow.off_restrict_iff a hu _).mpr
  exact (((mem_weightStalk_iff.mp ht).2.self_of_nhds) a).mono he

/-- A vector equality in the quotient suffices, with no inequality supplied.
`V`, the kernel and the isometric realization can all vary with the point. -/
theorem slow_of_quotient (a : Equation D y) (hu : U ∈ 𝓝 y)
    (ht : (↑t : Germ (punctOn D y U) (κ → ℂ)) ∈ weightStalk m y)
    (K : ∀ p, Submodule ℂ (V p)) (e : ∀ p, (V p ⧸ K p) →ₗᵢ[ℂ] H p.val)
    (he : ∀ᶠ p in punctOn D y U, J p.val (s p.val.val) = e p ((K p).mkQ (m p (t p)))) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (s p.val)‖) := by
  apply slow_of_weight a hu ht
  filter_upwards [he] with p hp
  rw [hp, LinearIsometry.norm_map, Submodule.mkQ_apply]
  exact Submodule.Quotient.norm_mk_le _ _

/-- Passing from any finite system of generators to all regular sections
uses the *holomorphic* coefficients of a stalk expansion. -/
theorem slow_of_generators (hd : IsClosed D) (a : Equation D y) (hs : B.RegAt y s)
    {d : ℕ} {v : Fin d → B.Raw} (hv : ∀ k, B.RegAt y (v k))
    (hg : s y ∈ Submodule.span (ℛ y) (Set.range fun k ↦ v k y))
    (hb : ∀ k, Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v k p.val)‖)) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (s p.val)‖) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hg
  obtain ⟨f,hf,_,he⟩ := expand_regular hs hv hc
  have h := Slow.combination (V := H) (v := fun k p ↦ J p (v k p.val))
    (u := fun k p ↦ residue p.val (f k p.val)) (t := fun k ↦ residue y (f k y))
    ((punct_val D y).eventually (a.pos hd)) hb (fun k ↦
      (HolSheaf.regAt_values (hf k)).1.continuousAt.tendsto.comp (punct_nhds D y))
  apply h.mono
  filter_upwards [(punct_nhds D y).eventually he] with p hp
  rw [← hp, map_sum]
  simp only [map_smulₛₗ, le_refl]

/-- A calculation with column norms gives all entries even without a horizontal
presentation, a fibrewise rank assumption, or continuity of the metrics. -/
theorem Atlas.slow_entry (C : Atlas B r ι) {i : ι} (hd : IsClosed D) (a : Equation D y)
    (hs : ∀ k, Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖C.columns J i p k‖))
    (j k : Fin r) : Slow (away D y) a.radius (fun z ↦ ‖C.matrix J i z j k‖) := by
  have hm : Set.range (fun p : Off D ↦ p.val) ∈ away D y := by
    filter_upwards [show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz
    exact ⟨⟨z,hz⟩,rfl⟩
  apply (Slow.comap_iff_of_mem hm _ _).mpr
  apply ((hs j).mul (hs k) ((punct_val D y).eventually (a.pos hd))
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)).mono
  filter_upwards with p
  rw [Function.comp_apply, C.matrix_off, Matrix.gram_apply]
  exact norm_inner_le_norm _ _

theorem Atlas.entries_of_generators (C : Atlas B r ι)
    (δ : (B.exterior r).Equiv (Z.holLine cxPt L).toMod) (hd : IsClosed D)
    (h : ∀ y : Z.ratPt, y.val.support ∈ D → ∃ (a : Equation D y) (d : ℕ) (v : Fin d → B.Raw),
      (∀ k, B.RegAt y (v k)) ∧ Submodule.span (ℛ y) (Set.range (fun k ↦ v k y)) = ⊤ ∧
      ∀ k, Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v k p.val)‖)) :
    (C.gramCover J δ).Entries := by
  intro y hy
  obtain ⟨i,hi⟩ := C.cover y
  obtain ⟨a,d,v,hv,hg,hb⟩ := h y hy
  exact ⟨i,hi,a,C.slow_entry (J := J) (i := i) hd a fun k ↦
    slow_of_generators hd a (C.regular i k hi) hv (hg.symm ▸ Submodule.mem_top) hb⟩
end Growth

section Lattice
open GeneralSNC.Descent
variable {k : ℕ} (S : GeneralSNC.Descent.System D k)

/-- Off the divisor we can evaluate the germ at the centre. We use the local
metric in the centre's own chart, so there is no choice of a reference chart. -/
def latticeRead : Readout S.bundle (fun _ : Off D ↦ EuclideanSpace ℂ (Fin k)) := fun p ↦
  let c := (S.coords p.val p.val).symm.toLinearMap
  let e : (Fin k → HolOs p.val) →ₛₗ[(HolRing.value (A := HolOs p.val)).toRingHom] Cn k :=
    { toFun := fun f j ↦ HolRing.value (f j)
      map_add' := by intro f g; funext j; exact map_add HolRing.value (f j) (g j)
      map_smul' := by intro a f; funext j; exact map_mul HolRing.value a (f j) }
  let j : S.lattice p.val →ₛₗ[(HolRing.value (A := HolOs p.val)).toRingHom]
      EuclideanSpace ℂ (Fin k) :=
    { toFun := fun u ↦ (S.chart p.val).meter p.val (e (c u))
      map_add' := by intro u v; rw [map_add, map_add, map_add]
      map_smul' := by intro a u; rw [map_smul, map_smulₛₗ, map_smul] }
  j

theorem latticeRead_germ (p : Off D) {v : Z.ratPt → Cn k} {s : S.bundle p.val}
    (hv : germAt D p.val v = (show S.lattice p.val from s).val) :
    latticeRead S p s = (S.chart p.val).meter p.val
      (((S.chart p.val).basis p.val).symm (v p.val)) := by
  let c := (S.coords p.val p.val).symm (show S.lattice p.val from s)
  have he : germAt D p.val v = (S.chart p.val).read p.val c := by
    rw [← S.coords_val p.val (S.center p.val), LinearEquiv.apply_symm_apply, hv]
  rw [Patch.read_apply, germ_eq, punct, eventually_comap] at he
  have h := he.self_of_nhdsWithin p.property p rfl
  rw [h, LinearEquiv.symm_apply_apply]
  exact congrArg ((S.chart p.val).meter p.val) (funext fun j ↦ (HolOs.rep_self (c j)).symm)

/-- For each regular section of the glued analytic lattice, its actual punctured
norm is slow. In particular no estimate on a new choice of frame is needed. -/
theorem latticeRead_slow {s : S.bundle.Raw} (hs : S.bundle.RegAt y s) (a : Equation D y) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖latticeRead S p (s p.val)‖) := by
  obtain ⟨v,hv⟩ := S.data.regAt_modSh.mp hs
  have hw := (S.lattice_iff y (S.center y) v).mp
    (hv.self_of_nhds.symm ▸ (show S.lattice y from s y).property)
  apply (Slow.off_restrict_iff a ((S.chart y).op.mem_nhds (S.center y)) _).mpr
  apply (hw.2.self_of_nhds a).mono
  filter_upwards [((punct_nhds D y).comp (punctOn_val D y (S.chart y).U)).eventually hv]
    with p hp
  rw [latticeRead_germ S p.val (s := s p.val.val) (v := v) hp]
  have h := (S.compares y p.val.val _ p.property (S.center _) p.val.property).1
    (((S.chart y).basis p.val.val).symm (v p.val.val))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.le
end Lattice

section Subquotient
open scoped InnerProductSpace
open GeneralSNC.Descent
variable {k : ℕ} (S : GeneralSNC.Descent.System D k)
    {P : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (u : P.Hom S.bundle)
    (q : P.Hom B) (hq : ∀ z, Surjective (q z))
local notation "V₀" => EuclideanSpace ℂ (Fin k)

/-- The subspace to divide out is determined by the sheaf kernel. Neither
`P` nor the kernel has to be a vector bundle. -/
def relations (p : Off D) : Submodule ℂ V₀ :=
  Submodule.span ℂ (Set.range fun x : (q p.val).ker ↦ latticeRead S p (u p.val x.val))

/-- Take the ordinary quotient Hilbert norm on the punctured fibres. -/
def project (p : Off D) : P p.val →ₛₗ[residue p.val] V₀ ⧸ relations S u q p where
  toFun x := (relations S u q p).mkQ (latticeRead S p (u p.val x))
  map_add' := by intro x y; rw [map_add, map_add, map_add]
  map_smul' := by intro a x; rw [map_smul, map_smulₛₗ, map_smul]

theorem project_ker (p : Off D) : (q p.val).ker ≤ (project S u q p).ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply (Submodule.Quotient.mk_eq_zero (relations S u q p)).mpr
  exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

/-- Descend evaluation to the quotient stalk before forming the Gram matrix.
This is allowed to be degenerate; the interior condition is separate. -/
def quotientRead (hq : ∀ z, Surjective (q z)) :
    Readout B (fun p : Off D ↦ ↥(relations S u q p)ᗮ) := fun p ↦
  let l := (q p.val).ker.liftQ (project S u q p) (project_ker S u q p)
  let e := ((q p.val).quotKerEquivOfSurjective (hq p.val)).symm
  { toFun := fun x ↦ (relations S u q p).quotientEquivOrthogonal (l (e x))
    map_add' := by intro x y; rw [map_add, map_add, map_add]
    map_smul' := by intro a x; rw [map_smul, map_smulₛₗ, map_smul] }

theorem quotientRead_apply (p : Off D) (x : P p.val) :
    quotientRead S u q hq p (q p.val x) =
      (relations S u q p).quotientEquivOrthogonal
        ((relations S u q p).mkQ (latticeRead S p (u p.val x))) := by
  simp only [quotientRead, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

/-- A regular section downstairs can be lifted as a germ, not necessarily on
its whole domain. The bound follows from the quotient norm, not a chosen
splitting with analytic or metric control. -/
theorem quotientRead_slow {s : B.Raw} (hs : B.RegAt y s) (a : Equation D y) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ ‖quotientRead S u q hq p (s p.val)‖) := by
  obtain ⟨x,hx⟩ := hq y (s y)
  obtain ⟨t,ht,et⟩ := P.exists_regAt x
  have he := (q.regAt ht).eventuallyEq hs (show q y (t y) = s y by rw [et, hx])
  apply (latticeRead_slow S (u.regAt ht) a).mono
  filter_upwards [(punct_nhds D y).eventually he] with p hp
  change q p.val (t p.val) = s p.val at hp
  rw [← hp, quotientRead_apply, LinearIsometryEquiv.norm_map]
  exact Submodule.Quotient.norm_mk_le _ _

variable (C : Atlas B r ι) (δ : (B.exterior r).Equiv (Z.holLine cxPt L).toMod)

/-- Every entry, not just every diagonal, is slow on every chart through
the centre for each choice of boundary equation. -/
theorem Atlas.subquotient_entry {i : ι} (hi : y ∈ C.region i)
    (a : Equation D y) (j l : Fin r) :
    Slow (away D y) a.radius (fun z ↦ ‖C.matrix (quotientRead S u q hq) i z j l‖) :=
  C.slow_entry S.snc.isClosed a
    (fun m ↦ quotientRead_slow S u q hq (C.regular i m hi) a) j l

theorem Atlas.subquotient_entries : (C.gramCover (quotientRead S u q hq) δ).Entries := by
  intro y _
  obtain ⟨i,hi⟩ := C.cover y
  obtain ⟨a⟩ := equation_exists S.snc.isCartier y
  exact ⟨i,hi,a,C.subquotient_entry S u q hq hi a⟩

theorem Atlas.subquotient_diagonals : (C.gramCover (quotientRead S u q hq) δ).Diagonals :=
  (C.subquotient_entries S u q hq δ).diagonals
end Subquotient

section Algebraic
variable {A : ModSh.{0,0,0} Z.X.𝒪} {w : ModSh.Map (Z.π.anHolMap cxPt) A B}

/-- A linear map out of a line taking some scalar to the wedge of a basis is
invertible. This also works for the empty wedge. -/
private theorem bijective_top {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (b : Basis (Fin r) R W) (f : R →ₗ[R] Wedge R r W) (a : R)
    (ha : f a = Wedge.wedge R r b) : Bijective f := by
  let e := Wedge.volume b
  have mul (x : R) : e (f x) = x * e (f 1) := by
    have hx := map_smul f x (1 : R)
    rw [smul_eq_mul, mul_one] at hx
    rw [hx, map_smul, smul_eq_mul]
  have hu : IsUnit (e (f 1)) := by
    apply isUnit_of_mul_isUnit_right (x := a)
    rw [← mul, ha, Wedge.volume_wedge, Basis.det_self]
    exact isUnit_one
  apply (Bijective.of_comp_iff' e.bijective f).mp
  rw [show (⇑e ∘ ⇑f) = fun x : R ↦ e (f 1) • x from
    funext fun x ↦ (mul x).trans (mul_comm _ _)]
  exact hu.smul_bijective

/-- For an actual analytification, the determinant line in the cover can be
chosen to be the given algebraic determinant. No GAGA or compactness needed. -/
def determinantBC (hw : w.IsBC) (ha : A.VBOfRank r) :
    (B.exterior r).Equiv (Z.holLine cxPt A.detLine).toMod := by
  let φ := Z.π.anHolMap cxPt
  let f := (φ.isBC_mapLine A.detLine).baseChange (w.exterior r) ha.detEquiv.symm.toHom
  refine (ModSh.Equiv.ofBijective f ?_).symm
  intro y
  obtain ⟨b⟩ := ha.exists_basis y.val.support
  apply bijective_top ((hw y).basis b) (f y) (φ y (ha.volume y.val.support b))
  have h := (φ.isBC_mapLine A.detLine).baseChange_apply (w.exterior r) ha.detEquiv.symm.toHom
    y (ha.volume y.val.support b)
  change f y (φ y (ha.volume y.val.support b)) = Wedge.mapₛₗ r (w y)
    ((ha.detLinearEquiv y.val.support).symm
      (ha.detLinearEquiv y.val.support (Wedge.wedge _ r b))) at h
  refine h.trans ?_
  rw [LinearEquiv.symm_apply_apply]
  refine (Wedge.mapₛₗ_wedge (w y) b).trans ?_
  exact congrArg (Wedge.wedge _ r) (funext fun j ↦ ((hw y).basis_apply b j).symm)

/-- A cover of the prescribed inverse determinant, computed from the
analytification of the algebraic bundle and the zero-weight subquotient. -/
theorem algebraic_subquotient {k : ℕ} (S : GeneralSNC.Descent.System D k)
    {P : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (u : P.Hom S.bundle)
    (q : P.Hom B) (hq : ∀ z, Surjective (q z)) (hw : w.IsBC) (ha : A.VBOfRank r) :
    ∃ C : Atlas B r Z.ratPt, (C.gramCover (quotientRead S u q hq) (determinantBC hw ha)).Diagonals := by
  have hb : B.VBOfRank r := fun z ↦ hw.isPullOn.freeAt univ_mem (ha _)
  obtain ⟨C⟩ := Atlas.exists_of_rank hb
  exact ⟨C,C.subquotient_diagonals S u q hq _⟩
end Algebraic

#print axioms Atlas.exists_of_rank
#print axioms Atlas.change_germ
#print axioms Atlas.change_hol_det
#print axioms Atlas.change_cocycle
#print axioms Atlas.change_det_ne
#print axioms Atlas.dual_change
#print axioms exists_determinant
#print axioms Atlas.columns_change
#print axioms Atlas.matrix_change
#print axioms Atlas.norm_det_change
#print axioms Atlas.gramCover
#print axioms slow_of_quotient
#print axioms Atlas.entries_of_generators
#print axioms latticeRead_slow
#print axioms quotientRead_slow
#print axioms Atlas.subquotient_entry
#print axioms Atlas.subquotient_diagonals
#print axioms determinantBC
#print axioms algebraic_subquotient

end Positive.Active.Deng.SatSingular.GramTransition
end
