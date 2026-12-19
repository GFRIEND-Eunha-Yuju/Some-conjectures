import PeriodFrames
import Q478.HodgeVariation

/-!
# The Hodge centralizer in the flat charts of `PeriodFrames` (§4.1–4.2)

Real endomorphisms are extended through the tensor identification of `ProductIsometry`.
The commutant is fixed on a connected chart while its Hodge grading varies with the flag.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.TransportAdapter
namespace Q478.Twelve.PeriodHodge
open PeriodLocal PeriodFrames LegendreProduct LegendreProduct.PolarizedOrbit

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
  {R N : Type} [TopologicalSpace R] [AddCommGroup N] [Module ℝ N]
  {s t : R → S} {e : S → R} {m : Composition s t}

section Inertia
variable {G Y V B W : Type} [Group G] [MulAction G Y] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {M : PeriodLocal.Model E G Y V B} {P : Patches M S}
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
  (C : FrameCover G W N P.U P.f s t e m)

/-- An identity germ on the atlas acts trivially on the actual stalk algebra. -/
theorem move_of_identity_germ (r : R) (h : s =ᶠ[𝓝 r] t) :
    C.move r (s r) (s r) rfl h.self_of_nhds.symm = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro w
  obtain ⟨z, hz⟩ := C.surj (s r)
  obtain ⟨v, rfl⟩ := (C.read (s r) z).surjective w
  rw [C.move_apply _ _ _ _ _ z hz]
  have hg : ∀ᶠ a in 𝓝 r, (1 : G) • P.f (s r) (s a) = P.f (s r) (t a) :=
    h.mono fun a ha ↦ by rw [one_smul, ha]
  apply Subtype.ext
  have he := C.read_conjugate (s r) (s r) r (P.mem _) (h.self_of_nhds ▸ P.mem (s r) :
    t r ∈ P.U (s r)) z hz.symm hg v
  refine he.trans ?_
  apply LinearMap.ext
  intro u
  change (1 : G) • (C.read (s r) z v).val ((1 : G)⁻¹ • u) = (C.read (s r) z v).val u
  simp

/-- Local injectivity of the coarse map at the common endpoint suffices for §4.2. -/
theorem move_inertia {D : Type*} (π : S → D) (r : R) (hr : t r = s r)
    (hb : ∀ᶠ a in 𝓝 r, π (s a) = π (t a)) {U : Set S} (hu : U ∈ 𝓝 (s r))
    (hinj : InjOn π U) : C.move r (s r) (s r) rfl hr = AlgEquiv.refl := by
  have h : s =ᶠ[𝓝 r] t := by
    filter_upwards [hb, C.charts.hs.continuousAt hu,
      C.charts.ht.continuousAt (show U ∈ 𝓝 (t r) by rw [hr]; exact hu)] with a ha hs ht
    exact hinj hs ht ha
  exact move_of_identity_germ C r h
end Inertia

variable {n : ℕ}

/-- Scalar extension of arbitrary endomorphisms, including nonunits. -/
def extendEnd (T : End ℝ (RealSpace n)) : End ℂ (Space n) :=
  (complexify n).toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ (complexify n).symm.toLinearMap

theorem extendEnd_include (T : End ℝ (RealSpace n)) (v : RealSpace n) :
    extendEnd T (includeReal n v) = includeReal n (T v) := by
  have h : includeReal n v = complexify n (1 ⊗ₜ[ℝ] v) := by simp
  rw [h]
  simp only [extendEnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  simp

theorem ext_real {A B : End ℂ (Space n)}
    (h : ∀ v, A (includeReal n v) = B (includeReal n v)) : A = B := by
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (complexify n).surjective v
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp only [complexify_tmul, map_smul, h]

/-- Naturality of the splitting, for the entire integral symplectic group. -/
theorem change_piece (g : integralSp n) (F : PeriodDomain n) (p : ℤ) (v : Space n)
    (hv : v ∈ (grading F).piece p) : extendReal g.val v ∈ (grading (g • F)).piece p := by
  have h₁ (u : Space n) (hu : u ∈ (grading F).piece 1) :
      extendReal g.val u ∈ (grading (g • F)).piece 1 := by
    change extendReal g.val u ∈ (F.val 1).map (extendReal g.val)
    exact ⟨u, hu, rfl⟩
  by_cases h : p = 1
  · subst p; exact h₁ _ hv
  by_cases k : p = 0
  · subst p
    have hi : realStructure (realStructure v) = v := by
      funext i; simp [realStructure, WeightOne.bar]
    have hu := h₁ _ ((grading_conj F (realStructure v)).mp (hi.symm ▸ hv))
    have hw := (grading_conj (g • F) _).mpr hu
    rwa [← extend_conj, hi] at hw
  · simp [grading, h, k] at hv
    rw [hv, map_zero]; exact zero_mem _

variable {f : E → PeriodTarget n} (P : Patches (flags f) S)

/-- Complex representation of the whole chart stabilizer. -/
def operators (i : S) : Set (End ℂ (Space n)) :=
  (fun g : integralSp n ↦ extendReal g.val) ''
    chartFixers (integralSp n) ((P.U i).domRestrict (P.f i))

theorem preserves (i x : S) (hx : x ∈ P.U i) :
    ∀ a ∈ operators P i, ∀ p v, v ∈ (grading (P.f i x)).piece p →
      a v ∈ (grading (P.f i x)).piece p := by
  rintro _ ⟨g, hg, rfl⟩ p v hv
  have he : g • P.f i x = P.f i x := hg ⟨x, hx⟩
  simpa only [he] using change_piece g _ p v hv

/-- The centralizer Hodge grading in one flat chart. -/
def chartGrading (i x : S) (hx : x ∈ P.U i) : HodgeGrading ℂ (commutant (operators P i)) :=
  (grading (P.f i x)).centralGrading (preserves P i x hx)

theorem chart_step (i x : S) (hx : x ∈ P.U i) (d : ℤ) :
    (chartGrading P i x hx).step d = (endStep (P.f i x).val d).comap
      (commutant (operators P i)).subtype := by
  rw [chartGrading, centralGrading_step, show (grading (P.f i x)).step = (P.f i x).val
    from funext (grading_step _)]

/-- The pointwise Higgs test uses the chart stabilizer, with no preservation input. -/
theorem chart_kernel (i x : S) (hx : x ∈ P.U i) (A : End ℂ (Space n))
    (ha : ∀ p v, v ∈ (grading (P.f i x)).piece p →
      A v ∈ (grading (P.f i x)).piece (p - 1)) :
    induced (operators P i) A = 0 ↔ A = 0 :=
  (grading (P.f i x)).kernel_iff (preserves P i x hx) ha

/-- The real chart fibre occurring as the target of `P.toChart`. -/
abbrev realChart (i : S) := fibre ℝ (RealSpace n) (integralSp n)
  ((P.U i).domRestrict (P.f i))

/-- The flat chart evaluation has values in the complex commutant. -/
def evaluate (i : S) : realChart P i →ₗ[ℝ] commutant (operators P i) where
  toFun T := ⟨extendEnd T.val, by
    rintro _ ⟨g, hg, rfl⟩
    apply ext_real
    intro v
    simp only [LinearMap.comp_apply, extend_include, extendEnd_include]
    exact congrArg (includeReal n) (T.property g hg v)⟩
  map_add' T U := by
    apply Subtype.ext
    change extendEnd (T.val + U.val) = extendEnd T.val + extendEnd U.val
    apply ext_real
    intro v
    simp only [LinearMap.add_apply, extendEnd_include, map_add]
  map_smul' a T := by
    apply Subtype.ext
    change extendEnd (a • T.val) = a • extendEnd T.val
    apply ext_real
    intro v
    simp only [LinearMap.smul_apply, extendEnd_include, map_smul]

private def reVec (n : ℕ) : Space n →ₗ[ℝ] RealSpace n where
  toFun v i := ((v i).1.re, (v i).2.re)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp [Complex.real_smul]

private def imVec (n : ℕ) : Space n →ₗ[ℝ] RealSpace n where
  toFun v i := ((v i).1.im, (v i).2.im)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp [Complex.real_smul]

private theorem re_split (a b : RealSpace n) :
    reVec n (includeReal n a + Complex.I • includeReal n b) = a := by
  funext i; simp [reVec, includeReal]

private theorem im_split (a b : RealSpace n) :
    imVec n (includeReal n a + Complex.I • includeReal n b) = b := by
  funext i; simp [imVec, includeReal]

private theorem split_vec (v : Space n) :
    includeReal n (reVec n v) + Complex.I • includeReal n (imVec n v) = v := by
  funext i
  apply Prod.ext <;> simp [reVec, imVec, includeReal, mul_comm Complex.I, Complex.re_add_im]

private theorem split_change (g : integralSp n) (v : Space n) :
    reVec n (extendReal g.val v) = g • reVec n v ∧
    imVec n (extendReal g.val v) = g • imVec n v := by
  have he := congrArg (extendReal g.val) (split_vec v)
  rw [map_add, map_smul, extend_include, extend_include] at he
  rw [← he, re_split, im_split]
  exact ⟨rfl, rfl⟩

/-- Both real and imaginary restrictions of a complex intertwiner commute with every
chart fixer. This also proves that no extra complex endomorphisms are being added. -/
theorem split_commutant (i : S) (T : commutant (operators P i)) :
    ∃ A B : realChart P i, T = evaluate P i A + Complex.I • evaluate P i B := by
  have hc (g : integralSp n) (hg : g ∈ chartFixers (integralSp n)
      ((P.U i).domRestrict (P.f i))) (v : RealSpace n) :
      T.val (includeReal n (g • v)) = extendReal g.val (T.val (includeReal n v)) := by
    have h := DFunLike.congr_fun (T.property _ ⟨g, hg, rfl⟩) (includeReal n v)
    rw [LinearMap.comp_apply, extend_include, LinearMap.comp_apply] at h
    exact h
  let A := (reVec n).comp ((T.val.restrictScalars ℝ).comp (includeReal n))
  let B := (imVec n).comp ((T.val.restrictScalars ℝ).comp (includeReal n))
  have ha : A ∈ realChart P i := by
    intro g hg v
    exact (congrArg (reVec n) (hc g hg v)).trans (split_change g _).1
  have hb : B ∈ realChart P i := by
    intro g hg v
    exact (congrArg (imVec n) (hc g hg v)).trans (split_change g _).2
  refine ⟨⟨A, ha⟩, ⟨B, hb⟩, Subtype.ext ?_⟩
  change T.val = extendEnd A + Complex.I • extendEnd B
  apply ext_real
  intro v
  rw [LinearMap.add_apply, LinearMap.smul_apply, extendEnd_include, extendEnd_include]
  exact (split_vec _).symm

private theorem tensor_split {W : Type} [AddCommGroup W] [Module ℝ W] (z : ℂ ⊗[ℝ] W) :
    ∃ a b : W, z = 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
  | tmul z w =>
    refine ⟨z.re • w, z.im • w, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    simp [Complex.real_smul, Complex.re_add_im]

/-- Actual scalar extension of the real centralizer, with a two-sided inverse. -/
def complexChart (i : S) : (ℂ ⊗[ℝ] ↥(realChart P i)) ≃ₗ[ℂ] commutant (operators P i) :=
  LinearEquiv.ofBijective ((evaluate P i).liftBaseChange ℂ) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨a, b, rfl⟩ := tensor_split (W := ↥(realChart P i)) z
      rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul] at hz
      have h (v : RealSpace n) := DFunLike.congr_fun (congrArg Subtype.val hz) (includeReal n v)
      have he (v : RealSpace n) : includeReal n (a.val v) + Complex.I • includeReal n (b.val v) = 0 := by
        rw [← extendEnd_include, ← extendEnd_include]
        exact h v
      have ha : a = 0 := Subtype.ext (LinearMap.ext fun v ↦
        (re_split _ _).symm.trans ((congrArg (reVec n) (he v)).trans (map_zero _)))
      have hb : b = 0 := Subtype.ext (LinearMap.ext fun v ↦
        (im_split _ _).symm.trans ((congrArg (imVec n) (he v)).trans (map_zero _)))
      simp [ha, hb]
    · intro T
      obtain ⟨a, b, rfl⟩ := split_commutant P i T
      exact ⟨1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b, by simp⟩)

variable [CompleteSpace E]

/-- Coordinates for the complexified *actual stalk*, at any point of a given chart. -/
def flat (i x : S) (hx : x ∈ P.U i) :
    (ℂ ⊗[ℝ] P.Space (RealSpace n) x) ≃ₗ[ℂ] commutant (operators P i) :=
  (LinearEquiv.baseChange ℝ ℂ _ _ (P.toChart (RealSpace n) i x hx).toLinearEquiv).trans
    (complexChart P i)

theorem flat_tmul (i x : S) (hx : x ∈ P.U i) (a : ℂ) (w : P.Space (RealSpace n) x) :
    (flat P i x hx (a ⊗ₜ[ℝ] w)).val = a • extendEnd (P.toChart (RealSpace n) i x hx w).val := by
  rw [flat, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, complexChart,
    LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul]
  rfl

variable (C : FrameCover (integralSp n) (RealSpace n) N P.U P.f s t e m)

/-- The flat identification is constant along chart paths for every complex tensor. -/
theorem parallel_flat (i : S) {x y : S} (hx : x ∈ P.U i) (hy : y ∈ P.U i)
    (p : Path x y) (hp : ∀ a, p a ∈ P.U i) (w : ℂ ⊗[ℝ] P.Space (RealSpace n) x) :
    flat P i y hy (LinearEquiv.baseChange ℝ ℂ _ _ (C.parallel (.mk p)) w) =
      flat P i x hx w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul a v =>
    apply Subtype.ext
    rw [LinearEquiv.baseChange_tmul, flat_tmul, flat_tmul, C.parallel_chart _ hx hy p hp]

/-- Pull the Hodge grading back along an actual linear equivalence. -/
def pullGrading {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (L : U ≃ₗ[ℂ] V) (D : HodgeGrading ℂ V) : HodgeGrading ℂ U where
  piece d := (D.piece d).comap L.toLinearMap
  degree := L.symm.toLinearMap ∘ₗ D.degree ∘ₗ L.toLinearMap
  homogeneous d u hu := by
    change L.symm (D.degree (L u)) = _
    rw [D.homogeneous d (L u) hu, map_smul, L.symm_apply_apply]
  decompose u := by
    obtain ⟨s, v, hv, he⟩ := D.decompose (L u)
    refine ⟨s, fun i ↦ L.symm (v i), fun i hi ↦ ?_, ?_⟩
    · change L (L.symm (v i)) ∈ D.piece i
      rw [L.apply_symm_apply]; exact hv i hi
    · rw [← map_sum, ← he, L.symm_apply_apply]

/-- Weight-zero Hodge grading on the complexification of the real stalk, read in chart `i`. -/
def stalkGrading (i x : S) (hx : x ∈ P.U i) :
    HodgeGrading ℂ (ℂ ⊗[ℝ] P.Space (RealSpace n) x) :=
  pullGrading (flat P i x hx) (chartGrading P i x hx)

/-- Equality with the full Hom filtration after passing to flat coordinates. -/
theorem stalk_step (i x : S) (hx : x ∈ P.U i) (d : ℤ) :
    (stalkGrading P i x hx).step d =
      ((endStep (P.f i x).val d).comap (commutant (operators P i)).subtype).comap
        (flat P i x hx).toLinearMap := by
  rw [← chart_step P i x hx d]
  apply le_antisymm
  · exact iSup₂_le fun j hj w hw ↦ (chartGrading P i x hx).piece_le_step hj hw
  · let L := flat P i x hx
    have h : (chartGrading P i x hx).step d ≤
        ((stalkGrading P i x hx).step d).comap L.symm.toLinearMap := by
      refine iSup₂_le fun j hj w hw ↦ (stalkGrading P i x hx).piece_le_step hj ?_
      change L (L.symm w) ∈ (chartGrading P i x hx).piece j
      rwa [L.apply_symm_apply]
    intro w hw
    have he : L.symm (L w) ∈ (stalkGrading P i x hx).step d := h hw
    rwa [L.symm_apply_apply] at he

/-- Scalar extension of the actual arrow on stalks. -/
def moveComplex (r : R) : (ℂ ⊗[ℝ] P.Space (RealSpace n) (s r)) ≃ₗ[ℂ]
    (ℂ ⊗[ℝ] P.Space (RealSpace n) (t r)) :=
  LinearEquiv.baseChange ℝ ℂ _ _ (C.move r (s r) (t r) rfl rfl).toLinearEquiv

private theorem conjugate_extend (g : integralSp n) (T : End ℝ (RealSpace n)) :
    (extendEnd (conjugateLinear g T)).comp (extendReal g.val) =
      (extendReal g.val).comp (extendEnd T) := by
  apply ext_real
  intro v
  simp only [LinearMap.comp_apply, extend_include, extendEnd_include]
  change includeReal n (g • T (g⁻¹ • g • v)) = includeReal n (g • T v)
  rw [inv_smul_smul]

/-- All representatives of the change of marking intertwine the complex stalk coordinates. -/
theorem move_flat (r : R) (i j : S) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    {g : integralSp n} (hg : ∀ᶠ a in 𝓝 r, g • P.f i (s a) = P.f j (t a))
    (w : ℂ ⊗[ℝ] P.Space (RealSpace n) (s r)) (v : Space n) :
    (flat P j (t r) hj (moveComplex P C r w)).val (extendReal g.val v) =
      extendReal g.val ((flat P i (s r) hi w).val v) := by
  induction w using TensorProduct.inductionOn with
  | add u w hu hw =>
    simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hu, hw]
  | tmul a w =>
    rw [moveComplex, LinearEquiv.baseChange_tmul, flat_tmul, flat_tmul]
    change (a • extendEnd (P.toChart _ j _ hj (C.move r _ _ rfl rfl w)).val) _ = _
    rw [C.move_chart i j r hi hj hg, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (a • ·) (DFunLike.congr_fun (conjugate_extend g _) v)

private theorem change_piece_iff (g : integralSp n) {F G : PeriodDomain n} (h : g • F = G)
    (p : ℤ) (v : Space n) : extendReal g.val v ∈ (grading G).piece p ↔ v ∈ (grading F).piece p := by
  subst G
  refine ⟨fun hv ↦ ?_, change_piece g F p v⟩
  have ht := change_piece g⁻¹ _ _ _ hv
  rw [inv_smul_smul] at ht
  change (extension g.val).symm (extension g.val v) ∈ (grading F).piece p at ht
  rwa [LinearEquiv.symm_apply_apply] at ht

/-- Arrow descent respects every homogeneous piece in any pair of connected lift charts. -/
theorem move_piece_iff (r : R) (i j : S) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    (d : ℤ) (w : ℂ ⊗[ℝ] P.Space (RealSpace n) (s r)) :
    moveComplex P C r w ∈ (stalkGrading P j (t r) hj).piece d ↔
      w ∈ (stalkGrading P i (s r) hi).piece d := by
  obtain ⟨g, hg⟩ := C.charts.change i j r hi hj
  have ht := change_piece_iff g hg.self_of_nhds
  constructor
  · intro hw p v hv
    apply (ht (p + d) ((flat P i (s r) hi w).val v)).mp
    rw [← move_flat P C r i j hi hj hg]
    exact hw p _ ((ht p v).mpr hv)
  · intro hw p v hv
    obtain ⟨u, rfl⟩ := (extension g.val).surjective v
    change (flat P j (t r) hj (moveComplex P C r w)).val (extendReal g.val u) ∈ _
    rw [move_flat P C r i j hi hj hg]
    exact (ht (p + d) _).mpr (hw p _ ((ht p u).mp hv))

include C in
/-- In particular the decomposition on a stalk is independent of the chart. -/
theorem piece_independent (x i j : S) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (d : ℤ) :
    (stalkGrading P i x hi).piece d = (stalkGrading P j x hj).piece d := by
  have hu : LinearEquiv.baseChange ℝ ℂ _ _ (C.move (e x) x x (C.es x) (C.et x)).toLinearEquiv =
      LinearEquiv.refl ℂ _ := by
    rw [C.move_unit]
    apply LinearEquiv.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul a w => rw [LinearEquiv.baseChange_tmul]; rfl
  have ha : ∀ (a b : S) (h₁ : s (e x) = a) (h₂ : t (e x) = b)
      (ha : a ∈ P.U i) (hb : b ∈ P.U j) (w : ℂ ⊗[ℝ] P.Space (RealSpace n) a),
      LinearEquiv.baseChange ℝ ℂ _ _ (C.move (e x) a b h₁ h₂).toLinearEquiv w ∈
        (stalkGrading P j b hb).piece d ↔ w ∈ (stalkGrading P i a ha).piece d := by
    rintro _ _ rfl rfl ha hb w
    exact move_piece_iff P C _ _ _ ha hb d w
  ext w
  have h := ha x x (C.es x) (C.et x) hi hj w
  rw [hu] at h
  exact h.symm

end Q478.Twelve.PeriodHodge
