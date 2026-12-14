import Q474.Arithmetic.ListSupport
import Q474.Decision.StepMerge
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.Group.Int

/-! Algebraic models for both cleared input lists. The finite free group
serves only in the proof of correctness of the linear decision procedure. -/
namespace Q474.Arithmetic
open MonoidAlgebra Q474.Decision
variable {K Γ : Type*} [Field K] [CommGroup Γ]

def Models (χ : Γ →* Kˣ) (L : List (K × Polynomial K))
    (P : MonoidAlgebra (Polynomial K) Γ) : Prop :=
  (∀ m, evalTermList L m = recurrenceEval ((Units.coeHom K).comp χ) m P) ∧
    (∀ γ ∈ P.coeff.support, ((χ γ : K), P.coeff γ) ∈ L) ∧
    ∀ z ∈ L, ∃ γ ∈ P.coeff.support, (χ γ : K) = z.1

theorem model_exists (χ : Γ →* Kˣ) (L : List (K × Polynomial K))
    (hd : (L.map Prod.fst).Nodup) (hn : ∀ z ∈ L, z.2 ≠ 0)
    (hb : ∀ z ∈ L, ∃ γ, (χ γ : K) = z.1) :
    ∃ P, Models χ L P := by
  classical
  choose b h using fun i : Fin L.length => hb _ (List.get_mem L i)
  have hi : Function.Injective b := by
    intro i j hij
    apply roots_injective L hd
    change (L.get i).1 = (L.get j).1
    rw [← h i, ← h j, hij]
  let P : MonoidAlgebra (Polynomial K) Γ := ∑ i, single (b i) (L.get i).2
  have hp (i : Fin L.length) : P.coeff (b i) = (L.get i).2 := by
    unfold P
    rw [coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [coeff_single, Finsupp.single_eq_same]
    · intro j _ hj
      rw [coeff_single, Finsupp.single_apply]
      exact ite_eq_right (fun he => hj (hi he))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro m
    unfold P
    rw [termList_expansion, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [recurrenceEval, orbitEval_single, ← h i]
    rfl
  · intro γ hγ
    have he : ∃ i, b i = γ := by
      by_contra! hu
      apply (Finsupp.mem_support_iff.mp hγ)
      unfold P
      rw [coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_single, Finsupp.single_apply, ite_eq_right (hu j)]
    obtain ⟨i,rfl⟩ := he
    rw [hp, h]
    exact List.get_mem L i
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    exact ⟨b i, Finsupp.mem_support_iff.mpr (by rw [hp]; exact hn _ hz), h i⟩

theorem uniqueProds_basis {n : ℕ} (B : Module.Basis (Fin n) ℤ (Additive Γ)) :
    UniqueProds Γ := by
  let f : Γ →ₙ* (Fin n → Multiplicative ℤ) :=
    { toFun := fun x i => Multiplicative.ofAdd (B.repr (Additive.ofMul x) i)
      map_mul' := by
        intro x y
        funext i
        change Multiplicative.ofAdd (B.repr (Additive.ofMul x + Additive.ofMul y) i) = _
        rw [map_add, Finsupp.add_apply]
        rfl }
  have hi : Function.Injective f := by
    intro x y h
    have he : Additive.ofMul x = Additive.ofMul y := by
      apply B.repr.injective
      exact Finsupp.ext fun i => congrArg Multiplicative.toAdd (congrFun h i)
    exact congrArg Additive.toMul he
  exact UniqueProds.of_injective_mulHom f hi inferInstance

variable [NumberField K]

theorem cleared_pair_models (F G : List (K × Polynomial K)) (d r : ℕ) :
    ∃ H : Subgroup Kˣ, UniqueProds H ∧
      ∃ P Q, Models H.subtype (clearedTerms F d r) P ∧ Models H.subtype (clearedTerms G d r) Q := by
  classical
  let L := clearedTerms F d r ++ clearedTerms G d r
  have hx (i : Fin L.length) : ∃ x : Kˣ,
      (x : K) ^ torsionStep (Module.finrank ℚ K) d = (L.get i).1 := by
    rcases List.mem_append.mp (List.get_mem L i) with h | h
    · exact clearedTerms_power F d r h
    · exact clearedTerms_power G d r h
  choose b hb using hx
  obtain ⟨H, _, _, ⟨n, ⟨B⟩⟩, _, χ, g, _, hχ, hg⟩ :=
    rootPower_selection b _ (torsionStep_kills d)
  have hl (z : K × Polynomial K) (hz : z ∈ L) : ∃ γ : H, (H.subtype γ : K) = z.1 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    refine ⟨g i, ?_⟩
    change ((g i : Kˣ) : K) = _
    rw [← hχ, hg, Units.val_pow_eq_pow_val, hb]
  obtain ⟨P,hP⟩ := model_exists H.subtype (clearedTerms F d r) (reducedTerms_nodup _)
    (fun z hz => (reducedTerms_nonzero _ z hz).2)
    (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))
  obtain ⟨Q,hQ⟩ := model_exists H.subtype (clearedTerms G d r) (reducedTerms_nodup _)
    (fun z hz => (reducedTerms_nonzero _ z hz).2)
    (fun z hz => hl z (List.mem_append.mpr (Or.inr hz)))
  exact ⟨H, uniqueProds_basis B, P, Q, hP, hQ⟩

end Q474.Arithmetic
