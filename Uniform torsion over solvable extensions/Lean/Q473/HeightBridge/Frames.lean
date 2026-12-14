import Mathlib

namespace Q473.Height

variable {ι F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]

theorem shift_at_point (value : ι → K) :
    ∃ c : ι → ℚ, ∀ i, value i + algebraMap ℚ K (c i) ≠ 0 := by
  classical
  refine ⟨fun i => if value i = 0 then 1 else 0, ?_⟩
  intro i
  by_cases h : value i = 0 <;> simp [h]

theorem shift_differential (x : F) (c : ℚ) :
    KaehlerDifferential.D ℚ F (x + algebraMap ℚ F c) = KaehlerDifferential.D ℚ F x := by
  rw [map_add, Derivation.map_algebraMap, add_zero]

theorem dlog_frame_det [Fintype ι] [DecidableEq ι]
    (β b : Module.Basis ι F Ω[F⁄ℚ]) (x : ι → F)
    (hb : ∀ i, KaehlerDifferential.D ℚ F (x i) = b i) (c : ι → ℚ) :
    β.det (fun i => (x i + algebraMap ℚ F (c i))⁻¹ •
      KaehlerDifferential.D ℚ F (x i + algebraMap ℚ F (c i))) ≠ 0 := by
  have hn (i : ι) : x i + algebraMap ℚ F (c i) ≠ 0 := by
    intro h
    apply b.ne_zero i
    rw [← hb i, ← shift_differential (x i) (c i), h, map_zero]
  simp_rw [shift_differential, hb]
  have he : β.det (fun i => (x i + algebraMap ℚ F (c i))⁻¹ • b i) =
      (∏ i, (x i + algebraMap ℚ F (c i))⁻¹) • β.det b :=
    β.det.toMultilinearMap.map_smul_univ (fun i => (x i + algebraMap ℚ F (c i))⁻¹) b
  rw [he, smul_eq_mul]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hn i))
    (β.isUnit_det b).ne_zero

theorem finite_frame_cover {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    (U : A → Set X) (good : A → Prop) (ho : ∀ a, IsOpen (U a))
    (h : ∀ x : X, ∃ a, good a ∧ x ∈ U a) :
    ∃ s : Finset {a // good a}, (Set.univ : Set X) ⊆ ⋃ a ∈ s, U a.val := by
  apply isCompact_univ.elim_finite_subcover (fun a : {a // good a} => U a.val)
    (fun a => ho a.val)
  intro x _
  obtain ⟨a, ha, hx⟩ := h x
  exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩

end Q473.Height
