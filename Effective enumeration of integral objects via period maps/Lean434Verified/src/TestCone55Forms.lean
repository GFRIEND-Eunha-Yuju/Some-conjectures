import OAI.AlgebraicGeometry.SectionFields.EffectiveSystems
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 5000

section Exterior
variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {n : ℕ}

lemma pull_wedge (u : M →ₗ[R] N) (t : Fin n → M) :
    exteriorPullback (S := S) n u (exteriorPower.ιMulti R n t) =
      exteriorPower.ιMulti S n (u ∘ t) := by
  unfold exteriorPullback
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

lemma wedge_det (b : Module.Basis (Fin n) R M) (t : Fin n → M) :
    exteriorPower.ιMulti R n t = b.det t • exteriorPower.ιMulti R n b := by
  let l := (LinearMap.id (R := R) (M := R)).smulRight (exteriorPower.ιMulti R n b)
  have he : exteriorPower.ιMulti R n = l.compAlternatingMap b.det := by
    refine Module.Basis.ext_alternating b fun i h ↦ ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change exteriorPower.ιMulti R n (b ∘ σ) = (l.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
    simp [l,Module.Basis.det_self]
  exact DFunLike.congr_fun he t

lemma wedge_span (b : Module.Basis (Fin n) R M) (x : ⋀[R]^n M) :
    ∃ a : R, x = a • exteriorPower.ιMulti R n b := by
  let l := (exteriorPower.alternatingMapLinearEquiv b.det).smulRight (exteriorPower.ιMulti R n b)
  have he : (LinearMap.id : (⋀[R]^n M) →ₗ[R] (⋀[R]^n M)) = l := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro t
    simpa [l] using wedge_det b t
  exact ⟨_,DFunLike.congr_fun he x⟩

lemma wedge_ne_zero [Nontrivial R] (b : Module.Basis (Fin n) R M) :
    exteriorPower.ιMulti R n b ≠ 0 := by
  intro h
  have e := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  simp [Module.Basis.det_self] at e
end Exterior

section Regularity
variable (X : ComplexVariety) (x : X.scheme)
local notation "R" => (X.scheme.presheaf.stalk x)
local notation "K" => X.scheme.functionField

def topWedge {d : ℕ} (t : Fin d → K) : RationalTopForms X d :=
  exteriorPower.ιMulti K d (KaehlerDifferential.D ℂ K ∘ t)

lemma ord_local (hx : Order.coheight x = 1) {a : R} (ha : a ≠ 0) :
    X.scheme.ord (algebraMap R K a) x = ((Ring.ord R a).toNat : ℤ) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  rw [X.scheme.ord_eq_iff hx ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)]
  change Ring.ordFrac R (algebraMap R K a) = _
  rw [Ring.ordFrac_eq_ord _ ha, Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero ha)]
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (a := a) (by simpa))
  rw [← hn]
  simp

/-- The local generator criterion for the original OAI exterior pullback. -/
lemma regular_wedge {d : ℕ} (hx : Order.coheight x = 1) [IsIntegrallyClosed R]
    (t : Fin d → R) (b : Module.Basis (Fin d) R Ω[R⁄ℂ])
    (h : b.det (KaehlerDifferential.D ℂ R ∘ t) ≠ 0) :
    let ω := topWedge X (algebraMap R K ∘ t)
    ω ≠ 0 ∧ ∀ v : Kˣ, RegularAt X d x ((v : K) • ω) ↔
      0 ≤ X.scheme.ord (v : K) x + ((Ring.ord R (b.det (KaehlerDifferential.D ℂ R ∘ t))).toNat : ℤ) := by
  let u := KaehlerDifferential.map ℂ ℂ R K
  let c := b.det (KaehlerDifferential.D ℂ R ∘ t)
  have hc : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr h
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) R⁰
  have bc : IsBaseChange K u := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ R K
  let w := exteriorPower.ιMulti K d (u ∘ b)
  have hw : w ≠ 0 := by
    have eq : (u ∘ b) = ⇑(bc.basis b) := funext fun i ↦ (bc.basis_apply b i).symm
    unfold w
    rw [eq]
    exact wedge_ne_zero _
  have he : topWedge X (algebraMap R K ∘ t) = algebraMap R K c • w := by
    have ht : (KaehlerDifferential.D ℂ K ∘ (algebraMap R K ∘ t)) =
        u ∘ (KaehlerDifferential.D ℂ R ∘ t) :=
      funext fun i ↦ (KaehlerDifferential.map_D ℂ ℂ R K (t i)).symm
    unfold topWedge w
    rw [ht,← pull_wedge,wedge_det b, map_smul, pull_wedge, ← IsScalarTower.algebraMap_smul K]
  dsimp only
  rw [he]
  refine ⟨smul_ne_zero hc hw, fun v ↦ ?_⟩
  rw [smul_smul, ← ord_local X x hx h, ← X.scheme.ord_mul v.ne_zero hc]
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨a,rfl⟩ := wedge_span b α
    rw [map_smul, pull_wedge, ← IsScalarTower.algebraMap_smul K] at hα
    have ea : algebraMap R K a = (v : K) * algebraMap R K c :=
      smul_left_injective K hw hα
    have ha : a ≠ 0 := fun ez ↦ (mul_ne_zero v.ne_zero hc) (ea.symm.trans (by rw [ez,map_zero]))
    rw [← ea,ord_local X x hx ha]
    positivity
  · intro hh
    obtain ⟨a,ea⟩ := exists_stalk_element_of_ord_nonneg X.scheme x hx _ (mul_ne_zero v.ne_zero hc) hh
    refine ⟨a • exteriorPower.ιMulti R d b,?_⟩
    rw [map_smul, pull_wedge, ← IsScalarTower.algebraMap_smul K, ea]
end Regularity
