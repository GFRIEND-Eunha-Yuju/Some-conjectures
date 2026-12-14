import Mathlib

/-!
# Computing relations from a sublattice of bounded index

The input consists of known relations (the columns of β) and a positive D
such that every relation multiplied by D is a combination of these columns.
We recover the full kernel by at most D^t evaluations and add the t columns.
The columns may be dependent. No torsion assumption on G is needed.
-/

namespace Q472.Presentation.Division

variable {s t : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Coordinatewise Euclidean division is exact on every residue needed
for completeness. The zero test discards any extraneous nonrelations. -/
def generators (β : (Fin t → ℤ) →+ (Fin s → ℤ)) (f : (Fin s → ℤ) →+ G)
    (D : ℕ) : Finset (Fin s → ℤ) :=
  ((Finset.univ.image (fun a : Fin t → Fin D =>
      fun i => β (fun j => ((a j).val : ℤ)) i / (D : ℤ))).filter (fun y => f y = 0)) ∪
    Finset.univ.image (fun j : Fin t => β (Pi.single j (1 : ℤ)))

private theorem column_span (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (f : (Fin s → ℤ) →+ G) (D : ℕ) (q : Fin t → ℤ) :
    β q ∈ Submodule.span ℤ (↑(generators β f D) : Set (Fin s → ℤ)) := by
  have hexpand : q = ∑ j : Fin t, q j • Pi.single j (1 : ℤ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  rw [hexpand, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_zsmul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  change β (Pi.single j (1 : ℤ)) ∈ generators β f D
  unfold generators
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))

/-- Reducing the coefficients z modulo D produces a representative for x
modulo the column lattice. Division takes place only in the free group. -/
theorem representative (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (D : ℕ) (hD : 0 < D) (x : Fin s → ℤ) (z : Fin t → ℤ) (hz : D • x = β z) :
    ∃ (a : Fin t → Fin D) (q : Fin t → ℤ),
      (fun i => β (fun j => ((a j).val : ℤ)) i / (D : ℤ)) = x - β q := by
  have hpos : 0 < (D : ℤ) := by omega
  let a : Fin t → Fin D := fun j => ⟨(z j % (D : ℤ)).toNat, by
    have hlt := Int.emod_lt_of_pos (z j) hpos
    omega⟩
  let q : Fin t → ℤ := fun j => z j / (D : ℤ)
  have hsplit : z = (fun j => ((a j).val : ℤ)) + D • q := by
    funext j
    change z j = ((z j % (D : ℤ)).toNat : ℤ) + D • (z j / (D : ℤ))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), nsmul_eq_mul]
    exact (Int.emod_add_mul_ediv (z j) (D : ℤ)).symm
  have hres : β (fun j => ((a j).val : ℤ)) = D • (x - β q) := by
    rw [smul_sub, hz, hsplit, map_add, map_nsmul, add_sub_cancel_right]
  refine ⟨a, q, ?_⟩
  rw [hres]
  funext i
  change (D • (x - β q)) i / (D : ℤ) = (x - β q) i
  rw [Pi.smul_apply, nsmul_eq_mul]
  apply mul_right_cancel₀ hpos.ne'
  rw [Int.ediv_mul_cancel (dvd_mul_right (D : ℤ) ((x - β q) i)), mul_comm]

/-- The finite output spans exactly the integral relations. -/
theorem kernel_iff (β : (Fin t → ℤ) →+ (Fin s → ℤ)) (f : (Fin s → ℤ) →+ G)
    (D : ℕ) (hD : 0 < D) (hzero : ∀ z, f (β z) = 0)
    (hcover : ∀ x, f x = 0 → ∃ z, D • x = β z) (x : Fin s → ℤ) :
    f x = 0 ↔ x ∈ Submodule.span ℤ (↑(generators β f D) : Set (Fin s → ℤ)) := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hcover x hx
    obtain ⟨a, q, ha⟩ := representative β D hD x z hz
    have hmem : x - β q ∈ Submodule.span ℤ (↑(generators β f D) : Set (Fin s → ℤ)) := by
      apply Submodule.subset_span
      change x - β q ∈ generators β f D
      unfold generators
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩, by rw [map_sub, hx, hzero, sub_self]⟩)
    rw [← sub_add_cancel x (β q)]
    exact Submodule.add_mem _ hmem (column_span β f D q)
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      change y ∈ generators β f D at hy
      unfold generators at hy
      rcases Finset.mem_union.mp hy with hres | hcol
      · exact (Finset.mem_filter.mp hres).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hcol
        exact hzero _
    | zero => exact map_zero f
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul n u _ hu => rw [map_zsmul, hu, smul_zero]

end Q472.Presentation.Division
