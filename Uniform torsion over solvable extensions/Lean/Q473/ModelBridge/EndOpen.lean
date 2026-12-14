import Q473.ModelBridge.EndRank
import Q473.Variety.Open

/-! Closed fibres of the conjugation action are enough. Countability of
the automorphisms of the endomorphism lattice and the Baire theorem
yield an open kernel without choosing a field of definition for each map. -/

open Filter Topology Q473.Variety
namespace Q473.ModelBridge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem open_kernel_of_countable_target [BaireSpace G]
    {T : Type*} [Group T] [Countable T] (ρ : G →* T)
    (hc : ∀ t, IsClosed {σ : G | ρ σ = t}) : IsOpen (ρ.ker : Set G) := by
  have hu : ⋃ t : T, {σ : G | ρ σ = t} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro σ
    exact Set.mem_iUnion.mpr ⟨ρ σ, rfl⟩
  obtain ⟨t, σ, hσ⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have heq : ρ σ = t := interior_subset hσ
  apply ρ.ker.isOpen_of_one_mem_interior
  rw [mem_interior_iff_mem_nhds]
  have hcont : Continuous (fun τ : G => σ * τ) := continuous_const.mul continuous_id
  have hlim : Tendsto (fun τ : G => σ * τ) (𝓝 1) (𝓝 σ) :=
    hcont.tendsto' _ _ (mul_one σ)
  have hm : {τ : G | ρ (σ * τ) = t} ∈ 𝓝 1 :=
    hlim (mem_interior_iff_mem_nhds.mp hσ)
  apply Filter.mem_of_superset hm
  intro τ hτ
  change ρ (σ * τ) = t at hτ
  rw [map_mul, ← heq] at hτ
  exact (mul_left_cancel (hτ.trans (mul_one (ρ σ)).symm) : ρ τ = 1)

variable {X : Type*} [MulAction G X]

private theorem smul_eventually_eq (hx : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (σ : G) (x : X) : ∀ᶠ τ in 𝓝 σ, τ • x = σ • x := by
  have hcont : Continuous (fun τ : G => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have hlim : Tendsto (fun τ : G => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) :=
    hcont.tendsto' _ _ (inv_mul_cancel σ)
  have hm := hlim ((hx x).mem_nhds (show (1 : G) • x = x from one_smul G x))
  filter_upwards [hm] with τ hτ
  change (σ⁻¹ * τ) • x = x at hτ
  rwa [mul_smul, inv_smul_eq_iff] at hτ

theorem open_kernel_of_geometric_action [BaireSpace G]
    {R : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {M : Type} [AddCommGroup M] [MulAction G M]
    (hx : ∀ x : M, IsOpen {σ : G | σ • x = x})
    (act : R →+* AddMonoid.End M) (hinj : Function.Injective act)
    (ρ : G →* (R ≃ₗ[ℤ] R))
    (hconj : ∀ σ r x, act (ρ σ r) (σ • x) = σ • act r x) :
    IsOpen (ρ.ker : Set G) := by
  classical
  have : Countable (R ≃ₗ[ℤ] R) := by
    let f := fun (u : R ≃ₗ[ℤ] R) (i j : Fin (Module.finrank ℤ R)) =>
      (linearAutToGL R u).val i j
    apply Function.Injective.countable (f := f)
    intro a b h
    exact linearAutToGL_injective R (Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
  apply open_kernel_of_countable_target ρ
  intro t
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro σ hσ
  change ¬ ρ σ = t at hσ
  have hn : ¬ ∀ (r : R) (x : M), act (t r) (σ • x) = σ • act r x := by
    intro hall
    apply hσ
    apply LinearEquiv.ext
    intro r
    apply hinj
    apply AddMonoidHom.ext
    intro y
    have heq := (hconj σ r (σ⁻¹ • y)).trans (hall r (σ⁻¹ • y)).symm
    rwa [smul_inv_smul] at heq
  push Not at hn
  obtain ⟨r, x, hne⟩ := hn
  filter_upwards [smul_eventually_eq hx σ x, smul_eventually_eq hx σ (act r x)]
    with τ h₁ h₂
  change ¬ ρ τ = t
  intro he
  apply hne
  rw [← he, ← h₁, hconj, h₂]

end Q473.ModelBridge
