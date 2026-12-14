import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Lift an ordered list to the field it generates, retaining multiplicities. -/
noncomputable section
namespace Q472Jac
open OAI.NumberTheory.EffectiveVojta IntermediateField

private lemma liftList {U : Type} [Field U] [CharZero U]
    (K : IntermediateField ℚ U) (xs : List U) (h : ∀ x ∈ xs, x ∈ K) :
    ∃ ys : List K, ys.map K.val = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, hys⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨⟨a, h a List.mem_cons_self⟩ :: ys, ?_⟩
    rw [List.map_cons, hys]
    rfl

lemma generated_list {U : Type} [Field U] [CharZero U]
    (xs : List U) (hs : xs.sum = -1)
    (hn : ∀ ys : List U, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (B : Subfield U) (hB : ∀ x ∈ xs, x ∈ B) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
        (ev : K →+* U) (ys : List K),
      (∀ z, ev z ∈ B) ∧ ys.map ev = xs ∧
      adjoin ℚ {x | x ∈ ys} = ⊤ ∧ ys.sum = -1 ∧
      ∀ zs : List K, zs.Sublist ys → zs ≠ [] → zs.sum ≠ 0 := by
  classical
  let K := adjoin ℚ {x | x ∈ xs}
  have hK : K.toSubfield ≤ B := by
    apply adjoin_le_subfield
    · rintro _ ⟨q, rfl⟩
      exact SubfieldClass.ratCast_mem B q
    · exact fun _ hx => hB _ hx
  have hfin : {x | x ∈ xs}.Finite := by
    have he : {x | x ∈ xs} = (xs.toFinset : Set U) := by ext x; simp
    rw [he]
    exact xs.toFinset.finite_toSet
  have hfg : Algebra.EssFiniteType ℚ K := essFiniteType_iff.mpr (fg_adjoin_of_finite hfin)
  obtain ⟨ys, hys⟩ := liftList K xs fun _ hx => subset_adjoin _ _ hx
  refine ⟨K, inferInstance, inferInstance, hfg, K.val.toRingHom, ys,
    fun z => hK z.property, hys, ?_, ?_, ?_⟩
  · suffices h : letI : Algebra ℚ K := K.algebra'; adjoin ℚ {x | x ∈ ys} = ⊤ from h
    apply lift_injective K
    rw [lift_top, lift_adjoin]
    change adjoin ℚ _ = adjoin ℚ {x | x ∈ xs}
    congr 1
    ext x
    change (∃ y ∈ ys, K.val y = x) ↔ x ∈ xs
    conv_rhs => rw [← hys, List.mem_map]
  · apply K.val.toRingHom.injective
    have hys' : ys.map K.val.toRingHom = xs := hys
    rw [map_list_sum, hys', hs, map_neg, map_one]
  · intro zs hz hne hzero
    have hz' : (zs.map K.val).Sublist xs := by rw [← hys]; exact hz.map K.val
    apply hn _ hz' (by
      cases zs with
      | nil => exact (hne rfl).elim
      | cons => exact List.cons_ne_nil _ _)
    rw [← map_list_sum, hzero, map_zero]

universe u
variable {C : Type u} {M : ManySortedModel C} {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

private lemma bounds_list (xs : List (M.ty F)) :
    0 ≤ (xs.map M.height).sum ∧ ∀ x ∈ xs, M.height x ≤ (xs.map M.height).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg (M.height_nonneg a) ih.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_add_of_nonneg_right ih.1
    · exact (ih.2 x hx).trans (le_add_of_nonneg_left (M.height_nonneg _))

lemma list_mem_modest (xs : List (M.ty F)) {H : M.R}
    (heq : H = (xs.map M.height).sum) (hu : Unlimited H) :
    ∀ x ∈ xs, x ∈ M.modestField F hu := by
  intro x hx
  apply ManySortedModel.mem_modestField.mpr
  apply (Modest.self hu.nonneg).of_le (M.height_nonneg _)
  rw [heq]
  exact (bounds_list xs).2 x hx

private lemma small_list {H : M.R} (hu : Unlimited H) (xs : List (M.ty F))
    (h : ∀ x ∈ xs, x ∈ M.smallField F hu) : Little H (xs.map M.height).sum := by
  induction xs with
  | nil => simpa using Little.zero hu.nonneg
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact (ManySortedModel.mem_smallField.mp (h a List.mem_cons_self)).add
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma exists_large_entry (xs : List (M.ty F)) {H : M.R}
    (heq : H = (xs.map M.height).sum) (hu : Unlimited H) :
    ∃ x ∈ xs, x ∉ M.smallField F hu := by
  by_contra! h
  have hsmall : Little H H := by
    have ht := small_list hu xs h
    rwa [← heq] at ht
  exact (lt_irrefl H) (by simpa using hsmall.minor.lt hu.pos 1)

end Q472Jac
