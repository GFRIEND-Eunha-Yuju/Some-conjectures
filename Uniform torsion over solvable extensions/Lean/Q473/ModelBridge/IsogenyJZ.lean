import Q473.ModelBridge.Isogeny
import Q473.ModelBridge.Representatives

/-! Jordan--Zassenhaus for the product of two copies of the opposite
order controls both complementary right ideals at once. The underlying
integral lattice is always the entire order, of fixed rank. -/
noncomputable section
namespace Q473.ModelBridge

open Q473.Rank

variable {R : Type} [Ring R]

private def pairAction (e : R) (a : Rᵐᵒᵖ × Rᵐᵒᵖ) : R →+ R where
  toFun x := e * x * a.1.unop + (1 - e) * x * a.2.unop
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]; abel

private theorem split_sum (e x : R) : e * x + (1 - e) * x = x := by
  rw [sub_mul, one_mul, add_comm, sub_add_cancel]

private def splitAction (e : R) (he : e * e = e) :
    Rᵐᵒᵖ × Rᵐᵒᵖ →+* Module.End ℤ R where
  toFun a :=
    { toFun := pairAction e a
      map_add' := (pairAction e a).map_add
      map_smul' := by
        intro n x
        change pairAction e a (n • x) = n • pairAction e a x
        rw [map_zsmul] }
  map_zero' := by
    apply LinearMap.ext
    intro x
    change e * x * (0 : R) + (1 - e) * x * 0 = 0
    simp
  map_one' := by
    apply LinearMap.ext
    intro x
    change e * x * (1 : R) + (1 - e) * x * 1 = x
    rw [mul_one, mul_one, split_sum]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    change e * x * (a.1.unop + b.1.unop) + (1 - e) * x * (a.2.unop + b.2.unop) =
      (e * x * a.1.unop + (1 - e) * x * a.2.unop) +
      (e * x * b.1.unop + (1 - e) * x * b.2.unop)
    rw [mul_add, mul_add]
    abel
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    have h₁ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have h₂ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have h₃ : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h₂, sub_zero]
    change e * x * (b.1.unop * a.1.unop) + (1 - e) * x * (b.2.unop * a.2.unop) =
      e * (e * x * b.1.unop + (1 - e) * x * b.2.unop) * a.1.unop +
      (1 - e) * (e * x * b.1.unop + (1 - e) * x * b.2.unop) * a.2.unop
    simp only [mul_add, ← mul_assoc, h₁, h₂, h₃, he, zero_mul, add_zero, zero_add]

private theorem splitAction_diag (e : R) (he : e * e = e) (r x : R) :
    splitAction e he (MulOpposite.op r, MulOpposite.op r) x = x * r := by
  change e * x * r + (1 - e) * x * r = x * r
  rw [← add_mul, split_sum]

private theorem splitAction_fst (e : R) (he : e * e = e) :
    splitAction e he (1, 0) 1 = e := by
  change e * 1 * 1 + (1 - e) * 1 * 0 = e
  simp

private theorem conjugate_of_intertwiner {e f : R} (he : e * e = e) (hf : f * f = f)
    (φ : R ≃ₗ[ℤ] R) (h : ∀ a x, φ (splitAction e he a x) = splitAction f hf a (φ x)) :
    ∃ u : Rˣ, (u : R) * e * (↑u⁻¹ : R) = f := by
  have hφ (x : R) : φ x = φ 1 * x := by
    have hdiag := h (MulOpposite.op x, MulOpposite.op x) 1
    rw [splitAction_diag, splitAction_diag, one_mul] at hdiag
    exact hdiag
  have hright : φ 1 * φ.symm 1 = 1 := by rw [← hφ, φ.apply_symm_apply]
  have hleft : φ.symm 1 * φ 1 = 1 := by
    apply φ.injective
    rw [hφ (φ.symm 1 * φ 1), ← mul_assoc, hright, one_mul]
  have hfst := h (1, 0) 1
  rw [splitAction_fst, hφ e] at hfst
  change φ 1 * e = f * φ 1 * 1 + (1 - f) * φ 1 * 0 at hfst
  rw [mul_one, mul_zero, add_zero] at hfst
  refine ⟨⟨φ 1, φ.symm 1, hright, hleft⟩, ?_⟩
  change φ 1 * e * φ.symm 1 = f
  rw [hfst, mul_assoc, hright, mul_one]

/-- Only projections already admitting some isogeny enter the finite list. -/
theorem boundedCorners_of_jordanZassenhaus {N : Type} [Fintype N]
    (hR : Nonempty (R ≃ₗ[ℤ] (N → ℤ)))
    (jz : JordanZassenhaus.{0} (Rᵐᵒᵖ × Rᵐᵒᵖ) N) :
    ∃ B : ℕ, 0 < B ∧ BoundedCorners R B := by
  classical
  let I := {e : R // ∃ n : ℕ, CornerMultiplier e n}
  have idem (i : I) : i.val * i.val = i.val := by
    obtain ⟨_, _, _, _, h⟩ := i.property
    exact h.idem
  obtain ⟨s, hs, h⟩ := jz I (fun _ => R) (fun _ => hR)
    (fun i => splitAction i.val (idem i))
  haveI : Finite s := hs.to_subtype
  obtain ⟨B, hB, hb⟩ := uniform_corner_multiplier (fun _ : s => R)
    (fun j => j.val.val) (fun j => j.val.property)
  refine ⟨B, hB, ?_⟩
  intro e hmult
  let i : I := ⟨e, hmult⟩
  obtain ⟨j, hj, φ, hφ⟩ := h i
  obtain ⟨u, hu⟩ := conjugate_of_intertwiner (idem i) (idem j) φ hφ
  have hrev : (↑u⁻¹ : R) * j.val * (u : R) = e := by
    rw [← hu]
    simp [mul_assoc, i]
  exact hb R e ⟨⟨j, hj⟩, RingEquiv.refl R, u⁻¹, by simpa using hrev.symm⟩

universe u

/-- One multiplier bound works over the entire family of product orders. -/
theorem uniform_boundedCorners {ι : Type u} (T : ι → Type) [∀ i, Ring (T i)]
    [∀ i, Module.Free ℤ (T i)] [∀ i, Module.Finite ℤ (T i)]
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (T i ≃+* T j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{0} ((T j)ᵐᵒᵖ × (T j)ᵐᵒᵖ)
      (Fin (Module.finrank ℤ (T j)))) :
    ∃ B : ℕ, 0 < B ∧ ∀ i, BoundedCorners (T i) B := by
  classical
  haveI : Fintype s := hs.fintype
  choose b hb using fun j : s => boundedCorners_of_jordanZassenhaus
    ⟨(Module.finBasis ℤ (T j.val)).equivFun⟩ (jz j.val j.property)
  refine ⟨Finset.univ.sup b + 1, Nat.succ_pos _, ?_⟩
  intro i
  obtain ⟨j, hj, ⟨φ⟩⟩ := rings i
  have hle : b ⟨j, hj⟩ ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ _)
  exact (hb ⟨j, hj⟩).2.transport φ (Nat.le_succ_of_le hle)

end Q473.ModelBridge
