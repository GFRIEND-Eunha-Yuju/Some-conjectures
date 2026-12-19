import Q478.LegendreExample

/-!
# The projective change of marking of the Legendre atlas

A noncentral orientation-preserving matrix can fix at most one point of the
upper half-plane. A chart cannot be constant on a neighbourhood, since its
fibres are finite. Consequently even at elliptic values the *germ* determines
an integral matrix up to sign. We use left actions, so the change from C to D
is the right factor in the composite from C through D to E.
-/

noncomputable section
open UpperHalfPlane Matrix.SpecialLinearGroup Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace Q478.Twelve.LegendrePeriod
open WeightOne

/-- Change of marking as an element of the same group used by the polarization. -/
def marking : SL(2, ℤ) →* 𝒮ℒ := (mapGL ℝ).rangeRestrict

theorem marking_surjective : Function.Surjective marking :=
  (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).rangeRestrict_surjective

theorem marking_smul (γ : SL(2, ℤ)) (z : ℍ) : marking γ • z = γ • z := rfl

/-- Projection to Mathlib's integral projective special linear group. -/
def projectMarking : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' _

theorem center_iff_sign (γ : SL(2, ℤ)) :
    γ ∈ Subgroup.center SL(2, ℤ) ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · left
      apply Subtype.ext
      simpa only [map_one, coe_one] using he.symm
    · right
      apply Subtype.ext
      simpa only [map_neg, map_one, coe_neg, coe_one] using he.symm
  · rintro (rfl | rfl) <;> apply Subgroup.mem_center_iff.mpr <;> intro g <;> simp

theorem projectMarking_eq_iff (γ δ : SL(2, ℤ)) :
    projectMarking γ = projectMarking δ ↔ δ = γ ∨ δ = -γ := by
  change (γ : PSL(2, ℤ)) = (δ : PSL(2, ℤ)) ↔ _
  rw [QuotientGroup.eq, center_iff_sign, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
  simp

/-- No extra stabilizer survives on a germ, including over 0 and 1728. -/
theorem Chart.germ_stabilizer_iff (C : Chart) {x : ℂ} (hx : x ∈ C.domain) (γ : SL(2, ℤ)) :
    (∀ᶠ t in 𝓝 x, γ • C.lift t = C.lift t) ↔ γ ∈ Subgroup.center SL(2, ℤ) := by
  constructor
  · intro h
    have hc : mapGL ℝ γ ∈ Subgroup.center (GL (Fin 2) ℝ) := by
      by_contra hn
      have hp : 0 < (mapGL ℝ γ).val.det := by
        change 0 < (marking γ).val.val.det
        rw [WeightOne.det_eq]
        exact one_pos
      have hell := isElliptic_of_exists_smul_eq_self hp hn ⟨C.lift x, h.self_of_nhds⟩
      have hm : {t | t ∈ C.domain ∧ C.lift t = fixedPt (mapGL ℝ γ) hell} ∈ 𝓝 x := by
        filter_upwards [C.isOpen_domain.eventually_mem hx, h] with t ht he
        exact ⟨ht, (gl_smul_eq_self_iff_eq_fixedPt hp hell).mp he⟩
      exact infinite_of_mem_nhds x hm (C.fibers _).1
    apply Subgroup.mem_center_iff.mpr
    intro δ
    apply (mapGL_injective (S := ℝ))
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp hc _
  · intro h
    rcases (center_iff_sign γ).mp h with rfl | rfl
    · exact Eventually.of_forall fun t ↦ one_smul _ _
    · exact Eventually.of_forall fun t ↦ (ModularGroup.SL_neg_smul _ _).trans (one_smul _ _)

/-- The two integral representatives of the same change differ at most by sign. -/
theorem Chart.transition_unique_sign (C D : Chart) {x : ℂ} (hx : x ∈ C.domain)
    {γ δ : SL(2, ℤ)} (hγ : ∀ᶠ t in 𝓝 x, γ • C.lift t = D.lift t)
    (hδ : ∀ᶠ t in 𝓝 x, δ • C.lift t = D.lift t) : δ = γ ∨ δ = -γ := by
  apply (projectMarking_eq_iff γ δ).mp
  apply QuotientGroup.eq.mpr
  apply (C.germ_stabilizer_iff hx (γ⁻¹ * δ)).mp
  filter_upwards [hγ, hδ] with t he hf
  rw [mul_smul, hf, ← he, inv_smul_smul]

/-- Equivalence of the polarized and upper half-plane versions of a germ. -/
theorem Chart.flag_germ_iff (C D : Chart) (x : ℂ) (γ : SL(2, ℤ)) :
    (∀ᶠ t in 𝓝 x, (C.flag t).map (act (marking γ)) = D.flag t) ↔
      ∀ᶠ t in 𝓝 x, γ • C.lift t = D.lift t := by
  simp only [flag, act_line, line_injective.eq_iff, marking_smul]

private theorem marking_neg_val (γ : SL(2, ℤ)) : (marking (-γ)).val = -(marking γ).val := by
  change mapGL ℝ (-γ) = -(mapGL ℝ γ)
  ext i j
  simp

/-- Uniqueness for the matrices used in `Chart.transition_germ`. -/
theorem Chart.transition_germ_unique (C D : Chart) {x : ℂ} (hx : x ∈ C.domain)
    {g h : 𝒮ℒ} (hg : ∀ᶠ t in 𝓝 x, g • C.lift t = D.lift t)
    (hh : ∀ᶠ t in 𝓝 x, h • C.lift t = D.lift t) : h = g ∨ h.val = -g.val := by
  obtain ⟨γ, rfl⟩ := marking_surjective g
  obtain ⟨δ, rfl⟩ := marking_surjective h
  rcases C.transition_unique_sign D hx (γ := γ) (δ := δ) hg hh with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (marking_neg_val _)

/-- Two constant changes on any nonempty open overlap agree up to the center. -/
theorem Chart.transition_unique (C D : Chart) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (hU : U ⊆ C.domain ∩ D.domain) {g h : 𝒮ℒ}
    (hg : ∀ t ∈ U, g • C.lift t = D.lift t) (hh : ∀ t ∈ U, h • C.lift t = D.lift t) :
    h = g ∨ h.val = -g.val := by
  obtain ⟨x, hx⟩ := hu
  exact C.transition_germ_unique D (hU hx).1 ((ho.eventually_mem hx).mono hg)
    ((ho.eventually_mem hx).mono hh)

theorem Chart.flag_transition_unique (C D : Chart) {x : ℂ} (hx : x ∈ C.domain)
    {g h : 𝒮ℒ} (hg : ∀ᶠ t in 𝓝 x, (C.flag t).map (act g) = D.flag t)
    (hh : ∀ᶠ t in 𝓝 x, (C.flag t).map (act h) = D.flag t) : h = g ∨ h.val = -g.val := by
  simp only [flag, act_line, line_injective.eq_iff] at hg hh
  exact C.transition_germ_unique D hx hg hh

/-- Representatives are chosen separately at each point of the overlap. -/
theorem Chart.exists_germMatrix (C D : Chart) (x : ↥(C.domain ∩ D.domain)) :
    ∃ γ : SL(2, ℤ), ∀ᶠ t in 𝓝 (x : ℂ), γ • C.lift t = D.lift t := by
  obtain ⟨g, hg⟩ := C.transition_germ D x.property.1 x.property.2
  obtain ⟨γ, rfl⟩ := marking_surjective g
  exact ⟨γ, hg⟩

def Chart.germMatrix (C D : Chart) (x : ↥(C.domain ∩ D.domain)) : SL(2, ℤ) :=
  (C.exists_germMatrix D x).choose

theorem Chart.germMatrix_spec (C D : Chart) (x : ↥(C.domain ∩ D.domain)) :
    ∀ᶠ t in 𝓝 (x : ℂ), C.germMatrix D x • C.lift t = D.lift t :=
  (C.exists_germMatrix D x).choose_spec

/-- The canonical Čech change from C to D on their actual intersection. -/
def Chart.cech (C D : Chart) (x : ↥(C.domain ∩ D.domain)) : PSL(2, ℤ) :=
  projectMarking (C.germMatrix D x)

/-- Independence of the choice of representative, in both directions. -/
theorem Chart.cech_eq_iff (C D : Chart) (x : ↥(C.domain ∩ D.domain)) (γ : SL(2, ℤ)) :
    C.cech D x = projectMarking γ ↔ ∀ᶠ t in 𝓝 (x : ℂ), γ • C.lift t = D.lift t := by
  rw [cech, projectMarking_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact C.germMatrix_spec D x
    · simp only [ModularGroup.SL_neg_smul]
      exact C.germMatrix_spec D x
  · exact C.transition_unique_sign D x.property.1 (C.germMatrix_spec D x)

theorem Chart.cech_eq_iff_flag (C D : Chart) (x : ↥(C.domain ∩ D.domain)) (γ : SL(2, ℤ)) :
    C.cech D x = projectMarking γ ↔
      ∀ᶠ t in 𝓝 (x : ℂ), (C.flag t).map (act (marking γ)) = D.flag t := by
  rw [C.flag_germ_iff, C.cech_eq_iff]

/-- The signs of the chosen lifts need not be locally constant, but their classes are. -/
theorem Chart.cech_locallyConstant (C D : Chart) : IsLocallyConstant (C.cech D) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y : ↥(C.domain ∩ D.domain) ↦ (y : ℂ)) (𝓝 x) (𝓝 (x : ℂ)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually (C.germMatrix_spec D x).eventually_nhds] with y hy
  exact (C.cech_eq_iff D y (C.germMatrix D x)).mpr hy

/-- Triple overlap, with the order dictated by the left modular action. -/
theorem Chart.cech_mul (C D E : Chart) {x : ℂ} (hc : x ∈ C.domain)
    (hd : x ∈ D.domain) (he : x ∈ E.domain) :
    D.cech E ⟨x, hd, he⟩ * C.cech D ⟨x, hc, hd⟩ = C.cech E ⟨x, hc, he⟩ := by
  symm
  unfold cech
  rw [← map_mul]
  apply (C.cech_eq_iff E ⟨x, hc, he⟩ _).mpr
  filter_upwards [C.germMatrix_spec D ⟨x, hc, hd⟩, D.germMatrix_spec E ⟨x, hd, he⟩]
    with t h₁ h₂
  rw [mul_smul, h₁, h₂]

theorem Chart.cech_one (C : Chart) {x : ℂ} (hc : x ∈ C.domain) :
    C.cech C ⟨x, hc, hc⟩ = 1 := by
  rw [← map_one projectMarking]
  exact (C.cech_eq_iff C _ _).mpr (Eventually.of_forall fun _ ↦ one_smul _ _)

theorem Chart.cech_inv (C D : Chart) {x : ℂ} (hc : x ∈ C.domain) (hd : x ∈ D.domain) :
    D.cech C ⟨x, hd, hc⟩ = (C.cech D ⟨x, hc, hd⟩)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((C.cech_mul D C hc hd hc).trans (C.cech_one hc))

/-- The unprojected composite is determined only up to the central sign. -/
theorem Chart.germMatrix_mul_sign (C D E : Chart) {x : ℂ} (hc : x ∈ C.domain)
    (hd : x ∈ D.domain) (he : x ∈ E.domain) :
    D.germMatrix E ⟨x, hd, he⟩ * C.germMatrix D ⟨x, hc, hd⟩ = C.germMatrix E ⟨x, hc, he⟩ ∨
    D.germMatrix E ⟨x, hd, he⟩ * C.germMatrix D ⟨x, hc, hd⟩ = -C.germMatrix E ⟨x, hc, he⟩ := by
  apply (projectMarking_eq_iff _ _).mp
  rw [map_mul]
  exact (C.cech_mul D E hc hd he).symm

/-- A single integral matrix realizes the whole connected overlap, both on the
polarized lines and as a representative of the canonical projective class. -/
theorem Chart.cech_on_connected (C D : Chart) {U : Set ℂ} (ho : IsOpen U)
    (hu : IsConnected U) (hU : U ⊆ C.domain ∩ D.domain) :
    ∃ γ : SL(2, ℤ), ∀ t (ht : t ∈ U), C.cech D ⟨t, hU ht⟩ = projectMarking γ ∧
      (C.flag t).map (act (marking γ)) = D.flag t := by
  obtain ⟨g, hg⟩ := C.transition D ho hu hU
  obtain ⟨γ, rfl⟩ := marking_surjective g
  refine ⟨γ, fun t ht ↦ ⟨(C.cech_eq_iff D _ γ).mpr ?_, ?_⟩⟩
  · exact (ho.eventually_mem ht).mono hg
  · rw [flag, act_line, hg t ht, flag]

/-- Bundled locally constant transition functions, indexed by actual overlaps. -/
def Chart.cechLC (C D : Chart) : LocallyConstant ↥(C.domain ∩ D.domain) PSL(2, ℤ) :=
  ⟨C.cech D, C.cech_locallyConstant D⟩

/-- The polarized Legendre atlas determines a unique locally constant projective
Čech cocycle. Its representatives, normalization, inverses and triple identity
are all conclusions. The group and the domains are independent of any choices. -/
theorem polarized_cech :
    ∃! P : ∀ C D : Chart, LocallyConstant ↥(C.domain ∩ D.domain) PSL(2, ℤ),
      (∀ (C D : Chart) (x : ↥(C.domain ∩ D.domain)), ∃ γ : SL(2, ℤ),
        P C D x = projectMarking γ ∧
          ∀ᶠ t in 𝓝 (x : ℂ), (C.flag t).map (act (marking γ)) = D.flag t) ∧
      (∀ (C : Chart) (x : ℂ) (hc : x ∈ C.domain), P C C ⟨x, hc, hc⟩ = 1) ∧
      (∀ (C D : Chart) (x : ℂ) (hc : x ∈ C.domain) (hd : x ∈ D.domain),
        P D C ⟨x, hd, hc⟩ = (P C D ⟨x, hc, hd⟩)⁻¹) ∧
      ∀ (C D E : Chart) (x : ℂ) (hc : x ∈ C.domain) (hd : x ∈ D.domain) (he : x ∈ E.domain),
        P D E ⟨x, hd, he⟩ * P C D ⟨x, hc, hd⟩ = P C E ⟨x, hc, he⟩ := by
  refine ⟨Chart.cechLC, ⟨?_, fun C _ hc ↦ C.cech_one hc,
    fun C D _ hc hd ↦ C.cech_inv D hc hd, fun C D E _ hc hd he ↦ C.cech_mul D E hc hd he⟩, ?_⟩
  · intro C D x
    exact ⟨C.germMatrix D x, rfl, (C.cech_eq_iff_flag D x _).mp rfl⟩
  · intro P hP
    funext C D
    apply DFunLike.ext
    intro x
    obtain ⟨γ, hγ, hg⟩ := hP.1 C D x
    exact hγ.trans ((C.cech_eq_iff_flag D x γ).mpr hg).symm

end Q478.Twelve.LegendrePeriod
end
