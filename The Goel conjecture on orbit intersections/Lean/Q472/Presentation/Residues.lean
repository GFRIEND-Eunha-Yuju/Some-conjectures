import Mathlib

/-!
# Computing all integral relations by finite residue tests

The columns of β generate a lattice containing every relation of f.
The given positive integer e kills the image of that lattice under f.
The algorithm tests at most e^t residue vectors and adds t known relations.
No independence of the columns is required.
-/

namespace Q472.Presentation.Residues

variable {s t : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Retain the residue images passing the exact zero test and include the
images of the standard basis vectors multiplied by e. -/
def generators (β : (Fin t → ℤ) →+ (Fin s → ℤ)) (f : (Fin s → ℤ) →+ G)
    (e : ℕ) : Finset (Fin s → ℤ) :=
  ((Finset.univ.image (fun a : Fin t → Fin e =>
      β (fun i => ((a i).val : ℤ)))).filter (fun y => f y = 0)) ∪
    Finset.univ.image (fun i : Fin t => β (e • Pi.single i (1 : ℤ)))

private theorem decompose (e : ℕ) (he : 0 < e) (x : Fin t → ℤ) :
    ∃ (a : Fin t → Fin e) (q : Fin t → ℤ),
      x = (fun i => ((a i).val : ℤ)) + e • q := by
  have he' : 0 < (e : ℤ) := by exact_mod_cast he
  let a : Fin t → Fin e := fun i =>
    ⟨(x i % (e : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (x i) he'
      omega⟩
  refine ⟨a, fun i => x i / (e : ℤ), ?_⟩
  funext i
  change x i = ((x i % (e : ℤ)).toNat : ℤ) + e • (x i / (e : ℤ))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ he'.ne'), nsmul_eq_mul]
  exact (Int.emod_add_mul_ediv (x i) (e : ℤ)).symm

private theorem multiples_mem (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (f : (Fin s → ℤ) →+ G) (e : ℕ) (q : Fin t → ℤ) :
    β (e • q) ∈ Submodule.span ℤ (↑(generators β f e) : Set (Fin s → ℤ)) := by
  have hexpand : e • q = ∑ i : Fin t, q i • (e • Pi.single i (1 : ℤ)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · change e • q j = q j • (e • (Pi.single j (1 : ℤ) : Fin t → ℤ) j)
      simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]
    · intro i _ hij
      simp [Pi.single_apply, hij, Ne.symm hij]
    · simp
  rw [hexpand, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  change β (e • Pi.single i (1 : ℤ)) ∈ generators β f e
  unfold generators
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- The computed finite list generates precisely the full integral kernel. -/
theorem kernel_iff (β : (Fin t → ℤ) →+ (Fin s → ℤ)) (f : (Fin s → ℤ) →+ G)
    (e : ℕ) (he : 0 < e) (hcover : ∀ y, f y = 0 → ∃ x, β x = y)
    (hkill : ∀ x, e • f (β x) = 0) (y : Fin s → ℤ) :
    f y = 0 ↔ y ∈ Submodule.span ℤ (↑(generators β f e) : Set (Fin s → ℤ)) := by
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hcover y hy
    obtain ⟨a, q, hx⟩ := decompose e he x
    rw [hx, map_add] at hy ⊢
    have hq : f (β (e • q)) = 0 := by rw [map_nsmul, map_nsmul, hkill]
    rw [map_add, hq, add_zero] at hy
    refine Submodule.add_mem _ ?_ (multiples_mem β f e q)
    apply Submodule.subset_span
    change β (fun i => ((a i).val : ℤ)) ∈ generators β f e
    unfold generators
    apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, hy⟩)
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      change z ∈ generators β f e at hz
      unfold generators at hz
      rcases Finset.mem_union.mp hz with hres | hmultiple
      · exact (Finset.mem_filter.mp hres).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmultiple
        rw [map_nsmul, map_nsmul, hkill]
    | zero => exact map_zero f
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul n u _ hu => rw [map_zsmul, hu, smul_zero]

end Q472.Presentation.Residues
