import Mathlib

/-!
# Q472. A common denominator and a scaled cover of the relation kernel

The point evaluation map is given together with independent columns and
one positive multiple of each generator in their span. The map
`relations` uses only the integer data of a common-denominator certificate.
Its image lies in the kernel and contains the kernel multiplied by that
denominator. This is the input for finite residue and division tests.
-/

namespace Q472.Presentation.Joint

variable {s r : ℕ} {G : Type*} [AddCommGroup G]

/-- Rescale each column by the product of all the other denominators. -/
def rescale (n : Fin s → ℕ) (y : Fin s → Fin r → ℤ) (i : Fin s) : Fin r → ℤ :=
  (∏ j ∈ Finset.univ.erase i, n j) • y i

theorem rescale_spec (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (n : Fin s → ℕ) (y : Fin s → Fin r → ℤ)
    (hy : ∀ i : Fin s, n i • f (Pi.single i (1 : ℤ)) = f (ι (y i)))
    (i : Fin s) :
    (∏ j, n j) • f (Pi.single i (1 : ℤ)) = f (ι (rescale n y i)) := by
  unfold rescale
  rw [← Finset.prod_erase_mul _ n (Finset.mem_univ i), mul_smul, hy,
    map_nsmul, map_nsmul]

theorem common_columns (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (hspan : ∀ i : Fin s, ∃ n : ℕ, 0 < n ∧ ∃ y, n • f (Pi.single i (1 : ℤ)) = f (ι y)) :
    ∃ D : ℕ, 0 < D ∧ ∃ Y : Fin s → Fin r → ℤ,
      ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (ι (Y i)) := by
  choose n hn h using hspan
  choose y hy using h
  exact ⟨∏ j, n j, Finset.prod_pos (fun j _ => hn j), rescale n y,
    rescale_spec f ι n y hy⟩

/-- The integral coordinate map with prescribed columns. -/
def coordinates (Y : Fin s → Fin r → ℤ) : (Fin s → ℤ) →+ (Fin r → ℤ) where
  toFun x := ∑ i, x i • Y i
  map_zero' := by simp
  map_add' := by
    intro x x'
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtract the lifted independent part from the scaled input. -/
def relations (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ)
    (Y : Fin s → Fin r → ℤ) : (Fin s → ℤ) →+ (Fin s → ℤ) where
  toFun x := D • x - ι (coordinates Y x)
  map_zero' := by simp
  map_add' := by
    intro x x'
    rw [smul_add, map_add, map_add]
    abel

private theorem expansion (x : Fin s → ℤ) :
    (∑ i, x i • (Pi.single i (1 : ℤ) : Fin s → ℤ)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [zsmul_eq_mul]
  · intro i _ hij
    simp [Pi.single_apply, hij, Ne.symm hij]
  · simp

theorem coordinates_spec (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ) (Y : Fin s → Fin r → ℤ)
    (hY : ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (ι (Y i)))
    (x : Fin s → ℤ) : D • f x = f (ι (coordinates Y x)) := by
  calc
    D • f x = D • f (∑ i, x i • (Pi.single i (1 : ℤ) : Fin s → ℤ)) := by
      rw [expansion]
    _ = f (ι (∑ i, x i • Y i)) := by
      rw [map_sum, Finset.smul_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, smul_comm D (x i), hY, map_zsmul, map_zsmul]
    _ = f (ι (coordinates Y x)) := rfl

/-- On every actual relation the constructed map acts by multiplication by D. -/
theorem certify (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (hι : Function.Injective (f.comp ι))
    (D : ℕ) (Y : Fin s → Fin r → ℤ)
    (hY : ∀ i : Fin s, D • f (Pi.single i (1 : ℤ)) = f (ι (Y i))) :
    (∀ z, f (relations ι D Y z) = 0) ∧
      ∀ x, f x = 0 → ∃ z, D • x = relations ι D Y z := by
  constructor
  · intro z
    change f (D • z - ι (coordinates Y z)) = 0
    rw [map_sub, map_nsmul, coordinates_spec f ι D Y hY, sub_self]
  · intro x hx
    have hzero : coordinates Y x = 0 := by
      apply hι
      change f (ι (coordinates Y x)) = f (ι 0)
      rw [← coordinates_spec f ι D Y hY, hx, smul_zero, map_zero, map_zero]
    refine ⟨x, ?_⟩
    change D • x = D • x - ι (coordinates Y x)
    rw [hzero, map_zero, sub_zero]

theorem exists_relations (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (hι : Function.Injective (f.comp ι))
    (hspan : ∀ i : Fin s, ∃ n : ℕ, 0 < n ∧ ∃ y, n • f (Pi.single i (1 : ℤ)) = f (ι y)) :
    ∃ D : ℕ, 0 < D ∧ ∃ β : (Fin s → ℤ) →+ (Fin s → ℤ),
      (∀ z, f (β z) = 0) ∧ ∀ x, f x = 0 → ∃ z, D • x = β z := by
  obtain ⟨D, hD, Y, hY⟩ := common_columns f ι hspan
  exact ⟨D, hD, relations ι D Y, certify f ι hι D Y hY⟩

end Q472.Presentation.Joint
