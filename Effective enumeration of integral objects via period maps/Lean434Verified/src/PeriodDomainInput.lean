import RelativeEnumeration
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# From real polarized Hodge filtrations to the local lifting input of §1.1

We use the Weil-operator convention for the polarization, with the global sign
absorbed in the real form. A type `(p,n-p)` vector has positive pairing
`i^(2p-n) Q(v, bar v)`. The auxiliary Hermitian form is conjugate-linear in
its first argument. Its marking is a finite basis unrelated to the group.
-/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Twelve.PolarizedFrames Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Q478.Hodge.HodgeGrading Scheme.IdealSheafData
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.PeriodDomainInput

/-- A real polarization and fixed Hodge numbers, indexed by first Hodge degree. -/
structure Data (W : Type) [AddCommGroup W] [Module ℝ W] where
  weight : ℤ
  Q : LinearMap.BilinForm ℝ W
  parity : ∀ u v, Q v u = (-1 : ℝ) ^ weight * Q u v
  nondeg : Q.SeparatingRight
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi
  hodge : ℤ → ℕ

variable {W V : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Available coordinates when the input only specifies the real fibre. -/
def coordinates (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] (Fin (finrank ℂ (ℂ ⊗[ℝ] W)) → ℂ) :=
  (finBasis ℂ (ℂ ⊗[ℝ] W)).equivFun

namespace Data
variable (R : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

/-- The bilinear complexification, expressed in any model of the scalar extension. -/
def qC : LinearMap.BilinForm ℂ V :=
  (R.Q.baseChange ℂ).compl₁₂ b.symm.toLinearMap b.symm.toLinearMap

@[simp] theorem qC_real (u v : W) : R.qC b (realIn b u) (realIn b v) = (R.Q u v : ℂ) := by
  change R.Q.baseChange ℂ (b.symm (b (1 ⊗ₜ[ℝ] u))) (b.symm (b (1 ⊗ₜ[ℝ] v))) = _
  rw [b.symm_apply_apply, b.symm_apply_apply, LinearMap.BilinForm.baseChange_tmul]
  simp [Complex.real_smul]

theorem qC_conj (u v : V) : R.qC b (sigma b u) (sigma b v) = conj (R.qC b u v) := by
  rw [← split b u, ← split b v]
  simp only [map_add, map_smul, sigma_smul, sigma_in, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, qC_real, map_mul, Complex.conj_ofReal]

theorem qC_parity (u v : V) : R.qC b v u = (-1 : ℂ) ^ R.weight * R.qC b u v := by
  have hr (x y : W) : R.qC b (realIn b y) (realIn b x) =
      (-1 : ℂ) ^ R.weight * R.qC b (realIn b x) (realIn b y) := by
    rw [qC_real, qC_real, R.parity x y]; push_cast; rfl
  rw [← split b u, ← split b v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hr (realPart b u) (realPart b v), hr (imagPart b u) (realPart b v),
    hr (realPart b u) (imagPart b v), hr (imagPart b u) (imagPart b v)]
  ring

theorem qC_nondeg : (R.qC b).SeparatingRight := by
  intro v hv
  have z (u : W) : (R.Q u (realPart b v) : ℂ) + Complex.I * R.Q u (imagPart b v) = 0 := by
    have h := hv (realIn b u)
    rw [← split b v, map_add, map_smul, smul_eq_mul, qC_real, qC_real] at h
    exact h
  have hr : realPart b v = 0 := R.nondeg _ fun u ↦ by
    simpa using congrArg Complex.re (z u)
  have hi : imagPart b v = 0 := R.nondeg _ fun u ↦ by
    simpa using congrArg Complex.im (z u)
  simpa [hr, hi] using (split b v).symm

/-- The induced Hermitian form, conjugate-linear in its first slot. -/
def hermitian : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ where
  toFun u := (Complex.I ^ R.weight) • (R.qC b (sigma b u))
  map_add' u v := by rw [map_add, map_add, smul_add]
  map_smul' a u := by rw [sigma_smul, map_smul, smul_comm]

theorem hermitian_apply (u v : V) :
    R.hermitian b u v = Complex.I ^ R.weight * R.qC b (sigma b u) v := rfl

private theorem phase (n : ℤ) : conj (Complex.I ^ n) = Complex.I ^ n * (-1 : ℂ) ^ n := by
  rw [map_zpow₀, Complex.conj_I, ← mul_zpow, mul_neg_one]

theorem hermitian_symm : (R.hermitian b).IsSymm := by
  constructor
  intro u v
  rw [hermitian_apply, hermitian_apply, map_mul, phase, ← qC_conj, sigma_sigma,
    R.qC_parity b u (sigma b v), mul_assoc]

theorem hermitian_nondeg : (R.hermitian b).SeparatingRight := by
  intro v hv
  apply R.qC_nondeg b v
  intro u
  have h := hv (sigma b u)
  rw [hermitian_apply, sigma_sigma] at h
  exact (mul_eq_zero.mp h).resolve_left (zpow_ne_zero _ Complex.I_ne_zero)

/-- Translation of the two sign conventions, valid for negative indices too. -/
theorem weil (p : ℤ) (v : V) :
    (-1 : ℝ) ^ p * (R.hermitian b v v).re =
      (Complex.I ^ (2*p - R.weight) * R.qC b v (sigma b v)).re := by
  have he : Complex.I ^ (2*p - R.weight) = (-1 : ℂ) ^ p * conj (Complex.I ^ R.weight) := by
    rw [zpow_sub₀ Complex.I_ne_zero, zpow_mul, show Complex.I ^ (2 : ℤ) = -1 by
      norm_num [Complex.I_sq], map_zpow₀, Complex.conj_I, ← Complex.inv_I, inv_zpow, div_eq_mul_inv]
  rw [he, phase, hermitian_apply, R.qC_parity b v (sigma b v), mul_assoc, mul_assoc]
  rw [show (-1 : ℂ) ^ p = (((-1 : ℝ) ^ p : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re (↑((-1 : ℝ) ^ p) : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

variable [FiniteDimensional ℂ V]

/-- No marking is part of the real period-domain input. -/
def model : Model V where
  h := R.hermitian b
  symm := R.hermitian_symm b
  nondeg := R.hermitian_nondeg b
  Λ := Set.range (finBasis ℂ V)
  spans := (finBasis ℂ V).span_eq
  closed := (Set.finite_range _).isClosed
  discrete := (Set.finite_range _).isDiscrete
  lo := R.lo
  hi := R.hi
  le := R.le

theorem form (u v : W) :
    (R.model b).h (realIn b u) (realIn b v) = Complex.I ^ R.weight * (R.Q u v : ℂ) := by
  change R.hermitian b _ _ = _
  rw [hermitian_apply, sigma_in, qC_real]

/-- Complex conjugate of a subspace with respect to the real fibre. -/
def barStep (S : Submodule ℂ V) : Submodule ℂ V where
  carrier := {v | sigma b v ∈ S}
  add_mem' := by intro x y hx hy; change sigma b (x + y) ∈ S; rw [map_add]; exact add_mem hx hy
  zero_mem' := by change sigma b 0 ∈ S; rw [map_zero]; exact zero_mem _
  smul_mem' := by
    intro a x hx
    change sigma b (a • x) ∈ S
    rw [sigma_smul]
    exact S.smul_mem _ hx

/-- First-degree `p` part of a real weight-`n` filtration. -/
def piece (F : Fil V) (p : ℤ) := F p ⊓ barStep b (F (R.weight - p))

/-- Classical filtration conditions defining a common period domain. It suffices
that opposite steps span: directness follows from the bilinear relations. -/
structure Pure (F : Fil V) : Prop where
  anti : Antitone F
  top : F R.lo = ⊤
  bot : F (R.hi + 1) = ⊥
  span : ∀ p, F p ⊔ barStep b (F (R.weight + 1 - p)) = ⊤
  isotropic : ∀ p u v, u ∈ F p → v ∈ F (R.weight + 1 - p) → R.qC b u v = 0
  positive : ∀ p v, v ∈ R.piece b F p → v ≠ 0 →
    0 < (Complex.I ^ (2*p - R.weight) * R.qC b v (sigma b v)).re
  numbers : ∀ p, finrank ℂ (R.piece b F p) = R.hodge p

section Pure
variable {R b} {F : Fil V} (h : R.Pure b F)
include h

omit [FiniteDimensional ℂ V] in
theorem Pure.orth (p : ℤ) {u v : V} (hu : u ∈ F p)
    (hv : v ∈ barStep b (F (R.weight + 1 - p))) : R.hermitian b u v = 0 := by
  have he := congrArg (starRingEnd ℂ) (h.isotropic p u (sigma b v) hu hv)
  rw [← qC_conj, sigma_sigma, map_zero] at he
  rw [hermitian_apply, he, mul_zero]

omit [FiniteDimensional ℂ V] in
/-- A vector orthogonal to an entire step belongs to the opposite conjugate
step. Nondegeneracy on the ambient space suffices. -/
theorem Pure.orthogonal (p : ℤ) :
    (F p).orthogonalBilin (R.hermitian b) = barStep b (F (R.weight + 1 - p)) := by
  refine le_antisymm ?_ (fun v hv u hu ↦ h.orth p hu hv)
  intro v hv
  have splitAt (w : V) : ∃ a ∈ F p, ∃ d ∈ barStep b (F (R.weight + 1 - p)), a + d = w :=
    Submodule.mem_sup.mp (by rw [h.span]; exact Submodule.mem_top)
  obtain ⟨a, ha, d, hd, rfl⟩ := splitAt v
  have az : a = 0 := by
    apply R.hermitian_nondeg b
    intro w
    obtain ⟨x, hx, y, hy, rfl⟩ := splitAt w
    have hx' := hv x hx
    rw [map_add, h.orth p hx hd, add_zero] at hx'
    rw [map_add, LinearMap.add_apply, hx', (R.hermitian_symm b).eq_iff.mp (h.orth p ha hy),
      add_zero]
  rwa [az, zero_add]

omit [FiniteDimensional ℂ V] in
theorem Pure.grade_eq (p : ℤ) :
    F p ⊓ (F (p + 1)).orthogonalBilin (R.hermitian b) = R.piece b F p := by
  rw [h.orthogonal, show R.weight + 1 - (p + 1) = R.weight - p by omega]
  rfl

/-- The Hermitian positivity required by `VHS.Flag` follows from the second
bilinear relation on the actual Hodge pieces. -/
theorem Pure.model_positive : (R.model b).Positive F := by
  refine ⟨h.anti, h.top, h.bot, ?_⟩
  intro p v hv hn ho
  change 0 < (-1 : ℝ) ^ p * (R.hermitian b v v).re
  rw [weil]
  refine h.positive p v ?_ hn
  rw [← h.grade_eq p]
  exact ⟨hv, ho⟩

theorem Pure.opposed (p : ℤ) : IsCompl (F p) (barStep b (F (R.weight + 1 - p))) := by
  rw [← h.orthogonal]
  exact (⟨F, h.model_positive⟩ : Flag (R.model b)).compl p

end Pure

/-- The pure domain carries the induced analytic structure from the flag variety. -/
abbrev Domain := {F : Flag (R.model b) // R.Pure b F.fil}

/-- Enter the domain using only a raw filtration and the classical relations. -/
def point (F : Fil V) (h : R.Pure b F) : R.Domain b := ⟨⟨F, h.model_positive⟩, h⟩

theorem grade (x : R.Domain b) (p : ℤ) : x.val.grade p = R.piece b x.val.fil p :=
  x.property.grade_eq p

theorem numbers (x : R.Domain b) (p : ℤ) : finrank ℂ (x.val.grade p) = R.hodge p := by
  rw [R.grade b, x.property.numbers]

theorem reality (x : R.Domain b) (p : ℤ) (v : V) (hv : v ∈ x.val.grade p) :
    sigma b v ∈ x.val.grade (R.weight - p) := by
  rw [R.grade b] at hv ⊢
  refine ⟨hv.2, ?_⟩
  change sigma b (sigma b v) ∈ x.val.fil (R.weight - (R.weight - p))
  rw [sigma_sigma, sub_sub_cancel]
  exact hv.1

section Action
variable (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries R.Q)

/-- The action on all positive flags attached to the concrete polarization. -/
@[instance_reducible] def flagAction : MulAction Γ (Flag (R.model b)) :=
  subgroupAction b R.Q (Complex.I ^ R.weight) (R.form b) Γ hΓ

include hΓ in
theorem preserves (g : Γ) (u v : V) : R.qC b (rho b g u) (rho b g v) = R.qC b u v := by
  have he := iso_of_polarization b R.Q (Complex.I ^ R.weight) (R.form b)
    (subgroup_preserves R.Q Γ hΓ) g (sigma b u) v
  change R.hermitian b _ _ = R.hermitian b _ _ at he
  rw [hermitian_apply, hermitian_apply, rho_sigma, sigma_sigma] at he
  exact mul_left_cancel₀ (zpow_ne_zero _ Complex.I_ne_zero) he

/-- Membership in the transported filtration is the ordinary real change of frame. -/
theorem mem_flagAction (g : Γ) (F : Flag (R.model b)) (i : ℤ) (v : V) :
    letI := R.flagAction b Γ hΓ
    rho b g v ∈ (g • F).fil i ↔ v ∈ F.fil i :=
  mem_realAction b R.Q (Complex.I ^ R.weight) (R.form b) (subgroup_preserves R.Q Γ hΓ) g F i v

/-- Invariance of the full pure domain, including each prescribed Hodge number. -/
theorem pure_smul (g : Γ) (F : R.Domain b) :
    letI := R.flagAction b Γ hΓ
    R.Pure b (g • F.val).fil := by
  let := R.flagAction b Γ hΓ
  let T := g • F.val
  have step (p : ℤ) (v : V) : rho b g v ∈ T.fil p ↔ v ∈ F.val.fil p :=
    R.mem_flagAction b Γ hΓ g F.val p v
  have barred (p : ℤ) (v : V) :
      rho b g v ∈ barStep b (T.fil p) ↔ v ∈ barStep b (F.val.fil p) := by
    change sigma b (rho b g v) ∈ T.fil p ↔ sigma b v ∈ F.val.fil p
    rw [rho_sigma, step]
  have parts (p : ℤ) (v : V) :
      rho b g v ∈ R.piece b T.fil p ↔ v ∈ R.piece b F.val.fil p :=
    and_congr (step p v) (barred _ v)
  refine ⟨T.pos.anti, T.pos.top, T.pos.bot, ?_, ?_, ?_, ?_⟩
  · intro p
    apply top_unique
    intro v _
    obtain ⟨w, rfl⟩ := (rho b g).surjective v
    have hw : w ∈ F.val.fil p ⊔ barStep b (F.val.fil (R.weight + 1 - p)) := by
      rw [F.property.span]; exact Submodule.mem_top
    obtain ⟨u, hu, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
    exact Submodule.mem_sup.mpr ⟨_, (step p u).mpr hu, _, (barred _ d).mpr hd, (map_add _ _ _).symm⟩
  · intro p u v hu hv
    obtain ⟨x, rfl⟩ := (rho b g).surjective u
    obtain ⟨y, rfl⟩ := (rho b g).surjective v
    rw [R.preserves b Γ hΓ]
    exact F.property.isotropic p x y ((step p x).mp hu) ((step _ y).mp hv)
  · intro p v hv hn
    obtain ⟨w, rfl⟩ := (rho b g).surjective v
    rw [rho_sigma, R.preserves b Γ hΓ]
    exact F.property.positive p w ((parts p w).mp hv) (fun hw ↦ hn (by rw [hw, map_zero]))
  · intro p
    have he : R.piece b T.fil p = (R.piece b F.val.fil p).map (rho b g).toLinearMap := by
      ext v
      obtain ⟨w, rfl⟩ := (rho b g).surjective v
      rw [parts, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    change finrank ℂ (R.piece b T.fil p) = _
    rw [he, LinearEquiv.finrank_map_eq, F.property.numbers]

/-- The isometry group of the real form acts on the pure period domain itself. -/
@[instance_reducible] def domainAction : MulAction Γ (R.Domain b) :=
  letI := R.flagAction b Γ hΓ
  { smul := fun g x ↦ ⟨g • x.val, R.pure_smul b Γ hΓ g x⟩
    one_smul := fun x ↦ Subtype.ext (one_smul Γ x.val)
    mul_smul := fun g k x ↦ Subtype.ext (mul_smul g k x.val) }

theorem holAt_domainAction :
    letI := R.domainAction b Γ hΓ
    ∀ (k : Γ) (x : R.Domain b), HolAt (fun y : R.Domain b ↦ k • y) x := by
  let := R.flagAction b Γ hΓ
  let := R.domainAction b Γ hΓ
  intro k x
  exact regAt_subtype.mpr ((holAt_subgroupAction b R.Q _ (R.form b) Γ hΓ k x.val).comp
    (f := fun y : R.Domain b ↦ y.val) regAt_subtype_val)

/-- Use the actual domain in the real polarized frame construction of §4. -/
def datum : letI := R.domainAction b Γ hΓ
    Datum b Γ (R.Domain b) (R.model b) := by
  letI := R.domainAction b Γ hΓ
  refine ⟨Subtype.val, R.weight, R.reality b, ?_,
    iso_of_polarization b R.Q _ (R.form b) (subgroup_preserves R.Q Γ hΓ),
    fun g y ↦ R.mem_flagAction b Γ hΓ g y.val⟩
  refine ⟨(Complex.I ^ R.weight) / conj (Complex.I ^ R.weight), ?_⟩
  intro u v
  change R.hermitian b _ _ = _ * conj (R.hermitian b u v)
  rw [hermitian_apply, hermitian_apply, map_mul, ← qC_conj, ← mul_assoc,
    div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (zpow_ne_zero _ Complex.I_ne_zero))]

theorem orbit_iff (x y : R.Domain b) :
    letI := R.domainAction b Γ hΓ
    MulAction.orbit Γ x = MulAction.orbit Γ y ↔
      ∃ k : Γ, ∀ p v, rho b k v ∈ y.val.fil p ↔ v ∈ x.val.fil p := by
  let := R.flagAction b Γ hΓ
  let := R.domainAction b Γ hΓ
  rw [← subgroup_orbit_iff b R.Q _ (R.form b) Γ hΓ, eq_comm,
    MulAction.orbit_eq_iff, MulAction.mem_orbit_iff]
  exact exists_congr fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

end Action

section Local
variable {Y : SchFT ℂ}

/-- Griffiths transversality on the smooth part of each reduced component.
The test is on sections whose values belong to the actual filtration locally.
No extension of the lift off its domain is part of this condition. -/
def Griffiths (A : Set Y.ratPt) (f : A → R.Domain b) : Prop :=
  ∀ Z : TopologicalSpace.Closeds Y.X, (Z : Set Y.X) ∈ irreducibleComponents Y.X →
    let i := (vanishingIdeal Z).subschemeι
    let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
    ∀ y : (i ≫ Y.π).An (Sp.pt (.id ℂ)), ∀ hy : j y ∈ A, (i ≫ Y.π).SmoothAt y.val.support →
      ∃ (n : ℕ) (c : Analytic.Chart ((i ≫ Y.π).An (Sp.pt (.id ℂ))) (Cn n)), y ∈ c.source ∧
        ∀ (u : Cn n) (p : ℤ) (s : Cn n → V), AnalyticAt ℂ s (c y) →
          (∀ᶠ w in 𝓝 (c y), ∃ hw : j (c.symm w) ∈ A,
            s w ∈ (f ⟨j (c.symm w), hw⟩).val.fil p) →
            fderiv ℂ s (c y) u ∈ (f ⟨j y, hy⟩).val.fil (p-1)

theorem branch {A : Set Y.ratPt} (ho : IsOpen A) {f : A → R.Domain b}
    (h : R.Griffiths (Y := Y) b A f) :
    BranchTransverse (Y := Y) A (fun x ↦ (f x).val) := by
  classical
  intro Z hZ i j y hy hs
  obtain ⟨n, c, hc, ht⟩ := h Z hZ y hy hs
  let F (w : Cn n) := if hw : j (c.symm w) ∈ A then (f ⟨j (c.symm w),hw⟩).val
    else (f ⟨j y,hy⟩).val
  have hφ : HolAt (j ∘ c.symm) (c y) :=
    (i.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
  have hm : (j ∘ c.symm) (c y) ∈ A := by rw [Function.comp_apply, c.left_inv hc]; exact hy
  have he : ∀ᶠ w in 𝓝 (c y), ∃ hw : j (c.symm w) ∈ A,
      F w = (f ⟨j (c.symm w),hw⟩).val := by
    filter_upwards [hφ.continuousAt.eventually (ho.eventually_mem hm)] with w hw
    exact ⟨hw, by simp [F, show j (c.symm w) ∈ A from hw]⟩
  refine ⟨n,c,F,hc,he,?_⟩
  intro u p s ha hmem
  have hfy : F (c y) = (f ⟨j y, hy⟩).val := by simp [F, c.left_inv hc, hy]
  change fderiv ℂ s (c y) u ∈ (F (c y)).fil (p-1)
  rw [hfy]
  apply ht u p s ha
  filter_upwards [he,hmem] with w hw hw'
  obtain ⟨hx, eq⟩ := hw
  exact ⟨hx, eq ▸ (show s w ∈ (F w).fil p from hw')⟩

universe u
variable {S : Scheme.{0}} {D : Atlas S} (Γ : Subgroup (W ≃ₗ[ℝ] W))
  (hΓ : Γ ≤ realIsometries R.Q) (J : ComplexAtlas D)

/-- Definition 1.2 on a complex atlas (used on `J.reduced` below). The index
universe is arbitrary. No topology or analytic structure on the quotient is used. -/
structure Lifts where
  Index : Type u
  dom : Index → Set J.obj.ratPt
  isOpen : ∀ i, IsOpen (dom i)
  cover : ∀ x, ∃ i, x ∈ dom i
  val : ∀ i, dom i → R.Domain b
  hol : ∀ i x, HolAt (val i) x
  discrete : ∀ i z, IsDiscrete (val i ⁻¹' {z})
  transverse : ∀ i, R.Griffiths (Y := J.obj) b (dom i) (val i)
  orbits : letI := R.domainAction b Γ hΓ
           ∀ i j (r : J.arr.ratPt) (hi : J.source r ∈ dom i) (hj : J.target r ∈ dom j),
           MulAction.orbit Γ (val i ⟨J.source r, hi⟩) =
             MulAction.orbit Γ (val j ⟨J.target r, hj⟩)

variable {R b Γ hΓ J}

/-- Shrink the index universe by using one member of the original cover per point.
All its values remain in the prescribed period domain. -/
def Lifts.presentation (L : R.Lifts b Γ hΓ J) :
    letI := R.flagAction b Γ hΓ
    J.GermPresentation.{0} Γ (R.model b) := by
  letI := R.flagAction b Γ hΓ
  let e := fun x ↦ (L.cover x).choose
  refine ⟨J.obj.ratPt, L.dom ∘ e, fun x y ↦ (L.val (e x) y).val, fun x ↦ L.isOpen (e x),
    fun x ↦ ⟨x, (L.cover x).choose_spec⟩, fun x y ↦ (L.hol (e x) y).subtype_val, ?_,
    fun x ↦ R.branch b (L.isOpen (e x)) (L.transverse (e x)), ?_⟩
  · intro x y
    filter_upwards [(discrete_fibres_iff_isolated _).mp (L.discrete (e x)) y] with z hz
    exact fun eq ↦ hz (Subtype.ext eq)
  · intro x y r hx hy
    let := R.domainAction b Γ hΓ
    have he := L.orbits (e x) (e y) r hx hy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp he.symm)
    exact (MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g, congrArg Subtype.val hg⟩)).symm

/-- The actual input to the relative enumeration theorem, at the same embedding,
on the same real fibre and with exactly the given isometry subgroup. -/
def Lifts.toPolarizedCover [Countable Γ] (L : R.Lifts b Γ hΓ J.reduced) : PolarizedCover J where
  W := W
  V := V
  M := R.model b
  b := b
  Q := R.Q
  c := Complex.I ^ R.weight
  form := R.form b
  Γ := Γ
  pres := hΓ
  presentation := L.presentation

end Local
