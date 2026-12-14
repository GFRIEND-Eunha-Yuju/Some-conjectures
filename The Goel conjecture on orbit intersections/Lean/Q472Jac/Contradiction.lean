import Q472Jac.Generated
import Q472Jac.Small
import Q472Jac.Chart
import Q472Jac.Basis
import Q472Jac.Gain
import Q472Jac.Eigen

/-! A logarithmic differential column separates the constant and
eigenvalue-one parts of a putative nondegenerate zero sum. -/
noncomputable section
namespace Q472Jac
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential

universe u
variable {C : Type u} (M : ManySortedModel C) (F : Fam C)
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

private lemma generated_contradiction
    (hJ : Transfer.NumberFieldJacobianBound M F)
    (hd : ∃ n : ℕ, M.degree F ≤ n)
    {H : M.R} (hu : Unlimited H) (hdsc : Minor H (M.disc F))
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (ev : K →+* M.ty F) (hht : ∀ x, Modest H (M.height (ev x)))
    (xs : List K) (hg : IntermediateField.adjoin ℚ {x | x ∈ xs} = ⊤)
    (hs : xs.sum = -1)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (hlarge : ∃ x ∈ xs, ev x ∉ M.smallField F hu)
    (hhit : ∀ x ∈ xs, Minor H (M.mean (M.hit (ev x)))) : False := by
  classical
  let E := (M.smallField F hu).comap ev
  have ht : ∃ x ∈ xs, ¬ IsAlgebraic E x := by
    obtain ⟨x, hx, hx'⟩ := hlarge
    exact ⟨x, hx, fun ha => hx' (small_of_algebraic M F hu ev x ha)⟩
  obtain ⟨I, hI, b, f, j, hb, hf, hmem, hj, he⟩ := exists_chart_basis E xs hg ht
  have hpen (i : I) : Minor H (M.mean (M.hit (ev (f i)))) := by
    rcases hmem i with hi | hi
    · have hl : Little H (M.height (ev (f i))) := hi
      exact minor_mean_hit_of_minor_height M hl.minor
    · exact hhit _ hi
  refine eigen_absurd (chartDerivation b j) xs hs hn ?_
    ⟨f j, hj, hf j, chartDerivation_self b j hb⟩
  intro x hx
  by_cases hc : x⁻¹ * chartDerivation b j x = 0
  · rw [hc, map_zero]
  have hx0 : x ≠ 0 := by
    intro hz
    exact hc (by simp [hz])
  have hminor : Minor H (M.height (ev (x⁻¹ * chartDerivation b j x))) := by
    refine minor_height_of_two_charts hJ hd hu hdsc ev hht b f (Function.update f j x)
      hf ?_ hpen ?_ (chart_det b hb) (chart_det_update b j hb x) hc
    · intro i
      by_cases hij : i = j
      · subst i
        simpa using hx0
      · rw [Function.update_of_ne hij]
        exact hf i
    · intro i
      by_cases hij : i = j
      · subst i
        simpa using hhit x hx
      · rw [Function.update_of_ne hij]
        exact hpen i
  have hsmall : x⁻¹ * chartDerivation b j x ∈ E := hminor.little (M.height_nonneg _)
  exact chartDerivation_of_coord b j (he _ hsmall)

theorem contradiction
    (hJ : Transfer.NumberFieldJacobianBound M F)
    (hd : ∃ n : ℕ, M.degree F ≤ n)
    (xs : List (M.ty F)) (hs : xs.sum = -1)
    (hn : ∀ ys : List (M.ty F), ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (H : M.R) (heq : H = (xs.map M.height).sum) (hu : Unlimited H)
    (hdsc : Minor H (M.disc F))
    (hhit : ∀ x ∈ xs, Minor H (M.mean (M.hit x))) : False := by
  obtain ⟨K, hK, hchar, hfg, ev, ys, hb, hys, hg, hs', hn'⟩ :=
    generated_list xs hs hn (M.modestField F hu) (list_mem_modest xs heq hu)
  refine generated_contradiction M F hJ hd hu hdsc ev
    (fun z => (ManySortedModel.mem_modestField (h := hu)).mp (hb z)) ys hg hs' hn' ?_ ?_
  · obtain ⟨x, hx, hlarge⟩ := exists_large_entry xs heq hu
    rw [← hys, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, hlarge⟩
  · intro y hy
    apply hhit
    rw [← hys, List.mem_map]
    exact ⟨y, hy, rfl⟩

end Q472Jac
