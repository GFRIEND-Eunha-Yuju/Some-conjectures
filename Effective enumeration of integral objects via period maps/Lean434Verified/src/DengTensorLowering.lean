import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # The Higgs operator on a tensor power, in tangent directions

Deng §3.2, (3.8) (`work/literature/deng.txt:639–649`). On a fibre, `θ` is the
contraction of the original field with a fixed direction. `tensorHiggs ι θ`
acts on the actual indexed tensor product, with `ι = Fin r` for the ordered
`r` factors. Only finite indexing and equality tests are needed; reindexing
preserves the grading and intertwines the operators.

For fixed original weight `m`, the second index is determined by the first:
`Q = r*m - P`. Integer indices avoid truncation at the bottom. We form sums
of images, without assuming that the given submodules split the module or
that tensoring preserves injections. `gradedHiggsField` keeps the dependence
on the direction linear; no identification with a sheaf of forms is used.
-/

noncomputable section
namespace Positive.Active.Deng.TensorGrading

set_option autoImplicit false

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

section Slots
variable [DecidableEq ι]

/-- Apply the given endomorphism in slot `i` and the identity everywhere else. -/
def slot (i : ι) : Module.End R M →ₗ[R] Module.End R (PiTensorProduct R (fun _ : ι => M)) :=
  (PiTensorProduct.mapMultilinear R (fun _ : ι => M) (fun _ => M)).toLinearMap (fun _ => 1) i

theorem slot_apply (i : ι) (θ : Module.End R M) :
    slot i θ = PiTensorProduct.map (Function.update (fun _ : ι => (1 : Module.End R M)) i θ) := rfl

theorem slot_tprod (i : ι) (θ : Module.End R M) (x : ι → M) :
    slot i θ (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (Function.update x i (θ (x i))) := by
  rw [slot_apply, PiTensorProduct.map_tprod]
  congr 1
  funext j
  exact Function.apply_update (fun k (f : Module.End R M) => f (x k)) (fun _ => 1) i θ j

/-- Different slots always commute; for the same slot only the original commutation is needed. -/
theorem slot_commute (i j : ι) (θ ψ : Module.End R M) (h : i = j → Commute θ ψ) :
    Commute (slot i θ) (slot j ψ) := by
  rw [slot_apply, slot_apply]
  apply Commute.map (f := PiTensorProduct.mapMonoidHom (R := R) (s := fun _ : ι => M))
  change _ * _ = _ * _
  funext k
  simp only [Pi.mul_apply]
  by_cases hi : k = i
  · subst k
    by_cases hj : i = j
    · subst j
      simp only [Function.update_self]
      exact (h rfl).eq
    · simp only [Function.update_of_ne hj, mul_one, one_mul]
  · simp only [Function.update_of_ne hi, mul_one, one_mul]

/-- Sum over all possible positions of a single Higgs operator, linear in that operator. -/
def tensorHiggs (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module.End R M →ₗ[R] Module.End R (PiTensorProduct R (fun _ : ι => M)) :=
  ∑ i : ι, slot i

variable [Fintype ι]

theorem tensorHiggs_apply (θ : Module.End R M) :
    tensorHiggs ι θ = ∑ i : ι, slot i θ := LinearMap.sum_apply _ _ _

/-- The Leibniz formula on arbitrary pure tensors, including the empty index type. -/
theorem tensorHiggs_tprod (θ : Module.End R M) (x : ι → M) :
    tensorHiggs ι θ (PiTensorProduct.tprod R x) =
      ∑ i, PiTensorProduct.tprod R (Function.update x i (θ (x i))) := by
  simp only [tensorHiggs_apply, LinearMap.sum_apply, slot_tprod]

/-- Commuting endomorphisms give commuting Higgs operators on the tensor power. -/
theorem tensorHiggs_commute {θ ψ : Module.End R M} (h : Commute θ ψ) :
    Commute (tensorHiggs ι θ) (tensorHiggs ι ψ) := by
  rw [tensorHiggs_apply, tensorHiggs_apply]
  exact Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ => slot_commute i j θ ψ (fun _ => h)

end Slots

section Grading
variable [Fintype ι]

/-- The submodule spanned by pure tensors of total first Hodge index `P`. -/
def grade (ι : Type*) [Fintype ι] (V : ℤ → Submodule R M) (P : ℤ) :
    Submodule R (PiTensorProduct R (fun _ : ι => M)) :=
  Submodule.span R {z | ∃ (p : ι → ℤ) (x : ι → M),
    (∑ i, p i) = P ∧ (∀ i, x i ∈ V (p i)) ∧ PiTensorProduct.tprod R x = z}

variable {V : ℤ → Submodule R M} {P : ℤ}

theorem tprod_mem_grade (p : ι → ℤ) (x : ι → M) (hp : (∑ i, p i) = P)
    (hx : ∀ i, x i ∈ V (p i)) : PiTensorProduct.tprod R x ∈ grade ι V P :=
  Submodule.subset_span ⟨p, x, hp, hx, rfl⟩

/-- Equivalently, sum the images of the tensor products of the individual pieces in (3.8). -/
theorem grade_eq_iSup_range (V : ℤ → Submodule R M) (P : ℤ) :
    grade ι V P = ⨆ (p : ι → ℤ) (_ : (∑ i, p i) = P),
      LinearMap.range (PiTensorProduct.mapIncl (fun i => V (p i))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, x, hp, hx, rfl⟩
    refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ?_)
    refine ⟨PiTensorProduct.tprod R (fun i => (⟨x i, hx i⟩ : V (p i))), ?_⟩
    rw [PiTensorProduct.mapIncl, PiTensorProduct.map_tprod]
    rfl
  · refine iSup₂_le fun p hp => ?_
    rw [PiTensorProduct.mapIncl, PiTensorProduct.map_range_eq_span_tprod]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact tprod_mem_grade p _ hp fun i => (x i).property

/-- Negative total degree forces a zero factor when all negative pieces vanish. -/
theorem grade_eq_bot_of_neg (hV : ∀ p < 0, V p = ⊥) (hP : P < 0) : grade ι V P = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, x, hp, hx, rfl⟩
  have hn : ¬ ∀ i, 0 ≤ p i := by
    intro h
    exact hP.not_ge (hp ▸ Finset.sum_nonneg (s := Finset.univ) fun i _ => h i)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hxi := hx i
  rw [hV _ (lt_of_not_ge hi), Submodule.mem_bot] at hxi
  exact (Submodule.mem_bot R).mpr ((PiTensorProduct.tprod R).map_coord_zero i hxi)

variable [DecidableEq ι] {θ : Module.End R M}

private theorem sum_update_pred (p : ι → ℤ) (i : ι) :
    (∑ j, Function.update p i (p i - 1) j) = (∑ j, p j) - 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), sub_add_eq_add_sub,
    Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- A single summand changes the index tuple only at the position it acts on. -/
theorem slot_tprod_mem_grade (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    (p : ι → ℤ) (x : ι → M) (hp : (∑ i, p i) = P) (hx : ∀ i, x i ∈ V (p i)) (i : ι) :
    slot i θ (PiTensorProduct.tprod R x) ∈ grade ι V (P - 1) := by
  rw [slot_tprod]
  refine tprod_mem_grade (Function.update p i (p i - 1)) _ ?_ ?_
  · rw [sum_update_pred, hp]
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
      exact hθ _ _ (hx i)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hx j

/-- Deng (3.8), contracted with a direction: the whole generated piece maps down one step. -/
theorem tensorHiggs_map_grade_le (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1)) (P : ℤ) :
    (grade ι V P).map (tensorHiggs ι θ) ≤ grade ι V (P - 1) := by
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, x, hp, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, tensorHiggs_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => slot_tprod_mem_grade hθ p x hp hx i

theorem tensorHiggs_mem_grade (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    {z : PiTensorProduct R (fun _ : ι => M)} (hz : z ∈ grade ι V P) :
    tensorHiggs ι θ z ∈ grade ι V (P - 1) :=
  tensorHiggs_map_grade_le hθ P ⟨z, hz, rfl⟩

/-- The induced arrow between the actual submodules of the tensor power. -/
def gradedHiggs (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1)) (P : ℤ) :
    grade ι V P →ₗ[R] grade ι V (P - 1) :=
  (tensorHiggs ι θ).restrict fun _ hz => tensorHiggs_mem_grade hθ hz

@[simp] theorem gradedHiggs_apply (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    (z : grade ι V P) : (gradedHiggs ι hθ P z).val = tensorHiggs ι θ z := rfl

/-- Each direction can be different. No commutativity is needed for an ordered product. -/
theorem tensorHiggs_prod_mem_grade (l : List (Module.End R M))
    (hl : ∀ θ ∈ l, ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    {z : PiTensorProduct R (fun _ : ι => M)} (hz : z ∈ grade ι V P) :
    (l.map (tensorHiggs ι)).prod z ∈ grade ι V (P - l.length) := by
  induction l with
  | nil => simpa using hz
  | cons θ l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons,
      Int.natCast_succ, sub_add_eq_sub_sub]
    exact tensorHiggs_mem_grade (hl θ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem θ hψ))

/-- The `n`-th power lowers the total degree by `n`. -/
theorem tensorHiggs_pow_mem_grade (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    {z : PiTensorProduct R (fun _ : ι => M)} (hz : z ∈ grade ι V P) (n : ℕ) :
    (tensorHiggs ι θ ^ n) z ∈ grade ι V (P - n) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Int.natCast_succ, sub_add_eq_sub_sub]
    exact tensorHiggs_mem_grade hθ ih

/-- For a nonnegatively graded module the power vanishes on grade `P` once `n > P`. -/
theorem tensorHiggs_pow_eq_zero (hθ : ∀ p, ∀ x ∈ V p, θ x ∈ V (p - 1))
    (hV : ∀ p < 0, V p = ⊥) {z : PiTensorProduct R (fun _ : ι => M)} (hz : z ∈ grade ι V P)
    {n : ℕ} (hn : P < n) : (tensorHiggs ι θ ^ n) z = 0 := by
  have ha := tensorHiggs_pow_mem_grade hθ hz n
  rw [grade_eq_bot_of_neg hV (sub_neg.mpr hn), Submodule.mem_bot] at ha
  exact ha

end Grading

section Naturality

variable {κ : Type*} {θ : Module.End R M} {ψ : Module.End R N}

theorem slot_natural [DecidableEq ι] (f : ι → M →ₗ[R] N) (i : ι)
    (h : f i ∘ₗ θ = ψ ∘ₗ f i) :
    PiTensorProduct.map f ∘ₗ slot i θ = slot i ψ ∘ₗ PiTensorProduct.map f := by
  rw [slot_apply, slot_apply, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, Function.update_self, h]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rfl

variable [Fintype ι] [Fintype κ]

/-- A tensor product of intertwining maps intertwines the two sums of slot operators. -/
theorem tensorHiggs_natural [DecidableEq ι] (f : ι → M →ₗ[R] N)
    (h : ∀ i, f i ∘ₗ θ = ψ ∘ₗ f i) :
    PiTensorProduct.map f ∘ₗ tensorHiggs ι θ = tensorHiggs ι ψ ∘ₗ PiTensorProduct.map f := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, tensorHiggs_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (slot_natural f i (h i)) z

/-- Grade-preserving maps in each slot preserve the total grade. -/
theorem map_grade_le {V : ℤ → Submodule R M} {W : ℤ → Submodule R N} (f : ι → M →ₗ[R] N)
    (hf : ∀ i p, ∀ x ∈ V p, f i x ∈ W p) (P : ℤ) :
    (grade ι V P).map (PiTensorProduct.map f) ≤ grade ι W P := by
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, x, hp, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, PiTensorProduct.map_tprod]
  exact tprod_mem_grade p _ hp fun i => hf i _ _ (hx i)

/-- Relabelling the factors transports the entire weight submodule onto the new one. -/
theorem reindex_grade (e : ι ≃ κ) (V : ℤ → Submodule R M) (P : ℤ) :
    (grade ι V P).map (PiTensorProduct.reindex R (fun _ : ι => M) e).toLinearMap =
      grade κ V P := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨p, x, hp, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    exact tprod_mem_grade (p ∘ e.symm) _ ((e.symm.sum_comp p).trans hp) fun i => hx (e.symm i)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, x, hp, hx, rfl⟩
    refine ⟨PiTensorProduct.tprod R (x ∘ e),
      tprod_mem_grade (p ∘ e) _ ((e.sum_comp p).trans hp) (fun i => hx (e i)), ?_⟩
    simp only [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, Function.comp_apply,
      Equiv.apply_symm_apply]

/-- Relabelling the slots commutes with the tensor Higgs operator. -/
theorem tensorHiggs_reindex [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (θ : Module.End R M)
    (z : PiTensorProduct R (fun _ : ι => M)) :
    PiTensorProduct.reindex R (fun _ : ι => M) e (tensorHiggs ι θ z) =
      tensorHiggs κ θ (PiTensorProduct.reindex R (fun _ : ι => M) e z) := by
  simp only [tensorHiggs_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_equiv e (by simp) ?_
  intro i _
  rw [slot_apply, slot_apply, ← PiTensorProduct.map_reindex]
  exact congrArg (fun g : κ → Module.End R M => PiTensorProduct.map g
    (PiTensorProduct.reindex R (fun _ : ι => M) e z))
      (Function.update_comp_equiv (fun _ : ι => (1 : Module.End R M)) e.symm i θ)

end Naturality

section Directions

variable {T : Type*} [AddCommMonoid T] [Module R T] {V : ℤ → Submodule R M}

/-- Retain linearity in the tangent direction after restricting the operator to each grade. -/
def gradedHiggsField (ι : Type*) [Fintype ι] [DecidableEq ι]
    (η : T →ₗ[R] Module.End R M) (hη : ∀ v p, ∀ x ∈ V p, η v x ∈ V (p - 1)) (P : ℤ) :
    T →ₗ[R] grade ι V P →ₗ[R] grade ι V (P - 1) where
  toFun v := gradedHiggs ι (hη v) P
  map_add' v w := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change tensorHiggs ι (η (v + w)) z.val = tensorHiggs ι (η v) z.val + tensorHiggs ι (η w) z.val
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change tensorHiggs ι (η (c • v)) z.val = c • tensorHiggs ι (η v) z.val
    rw [map_smul, map_smul, LinearMap.smul_apply]

variable [Fintype ι] [DecidableEq ι]
  (η : T →ₗ[R] Module.End R M) (hη : ∀ v p, ∀ x ∈ V p, η v x ∈ V (p - 1))

@[simp] theorem gradedHiggsField_apply (P : ℤ) (v : T) (z : grade ι V P) :
    (gradedHiggsField ι η hη P v z).val = tensorHiggs ι (η v) z := rfl

/-- Commuting contractions induce commuting squares between three successive grades. -/
theorem gradedHiggsField_integrable (comm : ∀ v w, Commute (η v) (η w)) (P : ℤ) (v w : T) :
    gradedHiggsField ι η hη (P - 1) v ∘ₗ gradedHiggsField ι η hη P w =
      gradedHiggsField ι η hη (P - 1) w ∘ₗ gradedHiggsField ι η hη P v := by
  apply LinearMap.ext
  intro z
  exact Subtype.ext (LinearMap.congr_fun (tensorHiggs_commute (ι := ι) (comm v w)).eq z.val)

end Directions

end Positive.Active.Deng.TensorGrading
end
