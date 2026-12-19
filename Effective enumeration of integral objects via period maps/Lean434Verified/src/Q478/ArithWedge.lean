import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Local algebra for the canonical generators in the arithmetic input.
The coordinates and the generation of the module by their differentials
are supplied on a chart. This file does not construct a scheme atlas. -/

namespace Q478.Arith

variable {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Leibniz rule suffices even after projecting to a quotient of differentials. -/
theorem chartForm_eq (d : R → M)
    (hd : ∀ a b, d (a * b) = a • d b + b • d a)
    {x y u : R} (hy : y = x * u) :
    x • d y - y • d x = x ^ 2 • d u := by
  rw [hy, hd, smul_add, smul_smul, smul_smul, add_sub_cancel_right, pow_two]

variable [LinearOrder I]

def chartForms (d : R → M) (x : I → R) : Set M :=
  {v | ∃ i j, i < j ∧ x i • d (x j) - x j • d (x i) = v}

theorem chartForms_span (d : R → M)
    (hd : ∀ a b, d (a * b) = a • d b + b • d a)
    (x u : I → R) (i : I) (hi : IsUnit (x i))
    (hu : ∀ j, x j = x i * u j)
    (hgen : Submodule.span R (Set.range (d ∘ u)) = ⊤) :
    Submodule.span R (chartForms d x) = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let P := Submodule.span R (chartForms d x)
  have h : x i • d (x j) - x j • d (x i) ∈ P := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact Submodule.subset_span (show _ ∈ chartForms d x from ⟨i, j, hij, rfl⟩)
    · rw [hij, sub_self]
      exact P.zero_mem
    · rw [← neg_sub]
      exact P.neg_mem (Submodule.subset_span
        (show _ ∈ chartForms d x from ⟨j, i, hij, rfl⟩))
  rw [chartForm_eq d hd (hu j)] at h
  obtain ⟨a, ha⟩ := (hi.pow 2).exists_left_inv
  have h' := P.smul_mem a h
  rw [smul_smul, ha, one_smul] at h'
  exact h'

/-- On the same patch, wedges of the ordered forms generate every exterior power. -/
theorem chartWedges_span (d : R → M)
    (hd : ∀ a b, d (a * b) = a • d b + b • d a)
    (x u : I → R) (i : I) (hi : IsUnit (x i))
    (hu : ∀ j, x j = x i * u j)
    (hgen : Submodule.span R (Set.range (d ∘ u)) = ⊤) (n : ℕ) :
    Submodule.span R (exteriorPower.ιMulti R n ''
      {v : Fin n → M | Set.range v ⊆ chartForms d x}) = ⊤ :=
  exteriorPower.ιMulti_span_of_span R n M (chartForms_span d hd x u i hi hu hgen)

theorem topWedge_eq_det {n : ℕ} (e : Module.Basis (Fin n) R M)
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = (e.toMatrix v).det • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun j hj => ?_
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective j (Finite.injective_iff_bijective.1 hj)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    change _ = Equiv.Perm.sign σ • (e.det e • f e)
    rw [Module.Basis.det_self, one_smul]
  exact congrArg (fun g : M [⋀^Fin n]→ₗ[R] N => g v) hf

theorem exteriorWedge_eq_det {n : ℕ} (e : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    exteriorPower.ιMulti R n v = (e.toMatrix v).det • exteriorPower.ιMulti R n e :=
  topWedge_eq_det e (exteriorPower.ιMulti R n) v

end Q478.Arith
