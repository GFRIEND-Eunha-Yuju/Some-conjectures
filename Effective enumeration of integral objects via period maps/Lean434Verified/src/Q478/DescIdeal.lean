import Mathlib

/-! Affine equations for the closed complement of the union of conjugate opens. -/

namespace Q478.Desc

variable {A B Ω ι G : Type*} [CommRing A] [CommRing B] [Field Ω]

noncomputable def reducedSum (I : ι → Ideal A) : Ideal A :=
  (⨆ i, I i).radical

theorem reducedSum_le_ker_iff (I : ι → Ideal A) (x : A →+* Ω) :
    reducedSum I ≤ RingHom.ker x ↔ ∀ i, I i ≤ RingHom.ker x := by
  rw [reducedSum, (RingHom.ker_isPrime x).radical_le_iff, iSup_le_iff]

theorem contracted_isRadical (f : B →+* A) (I : ι → Ideal A) :
    ((reducedSum I).comap f).IsRadical := by
  apply Ideal.IsRadical.comap
  exact Ideal.radical_isRadical _

variable [Group G] (ρ : G →* (A ≃+* A))

theorem reducedSum_stable (I : G → Ideal A)
    (transport : ∀ g i a, a ∈ I i → ρ g a ∈ I (g * i))
    (g : G) (a : A) (ha : a ∈ reducedSum I) : ρ g a ∈ reducedSum I := by
  have h : (⨆ i, I i) ≤ (⨆ i, I i : Ideal A).comap (ρ g).toRingHom := by
    refine iSup_le fun i b hb => ?_
    exact (le_iSup I (g * i)) (transport g i b hb)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
  rw [← map_pow]
  exact h hn

variable [Fintype G]

/-- Prime avoidance turns vanishing of orbit products into vanishing on
the whole stable ideal. Only the fixed-element lifting direction is needed. -/
theorem contracted_le_ker_iff (f : B →+* A) (J : Ideal A) (x : A →+* Ω)
    (fixed : ∀ a : A, (∀ g, ρ g a = a) → ∃ b, f b = a)
    (stable : ∀ g a, a ∈ J → ρ g a ∈ J) :
    J.comap f ≤ RingHom.ker (x.comp f) ↔ J ≤ RingHom.ker x := by
  classical
  constructor
  · intro h
    let P : G → Ideal A := fun g => RingHom.ker (x.comp (ρ g).toRingHom)
    have cover : (J : Set A) ⊆ ⋃ g ∈ (↑(Finset.univ : Finset G) : Set G), (P g : Set A) := by
      intro a ha
      have inv : ∀ k : G, ρ k (∏ g : G, ρ g a) = ∏ g : G, ρ g a := by
        intro k
        rw [map_prod]
        refine Fintype.prod_equiv (Equiv.mulLeft k) _ _ fun g => ?_
        change ρ k (ρ g a) = ρ (k * g) a
        rw [map_mul]
        rfl
      obtain ⟨b, hb⟩ := fixed _ inv
      have hmem : b ∈ J.comap f := by
        change f b ∈ J
        rw [hb]
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun g : G => ρ g a)
          (Finset.mem_univ (1 : G))
        rw [hc]
        exact J.mul_mem_right c (stable 1 a ha)
      have hz : x (f b) = 0 := h hmem
      rw [hb, map_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨g, hg, he⟩ := hz
      exact Set.mem_iUnion₂.mpr ⟨g, hg, he⟩
    obtain ⟨g, _, hg⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := P)
      (1 : G) 1 (fun i _ _ _ => RingHom.ker_isPrime (x.comp (ρ i).toRingHom))).mp cover
    intro a ha
    have hz : x (ρ g (ρ g⁻¹ a)) = 0 := hg (stable g⁻¹ a ha)
    change x ((ρ g * ρ g⁻¹) a) = 0 at hz
    rw [← map_mul, mul_inv_cancel, map_one] at hz
    exact hz
  · intro h b hb
    exact h (show f b ∈ J from hb)

theorem contracted_reducedSum_iff (f : B →+* A) (I : G → Ideal A) (x : A →+* Ω)
    (fixed : ∀ a : A, (∀ g, ρ g a = a) → ∃ b, f b = a)
    (transport : ∀ g i a, a ∈ I i → ρ g a ∈ I (g * i)) :
    (reducedSum I).comap f ≤ RingHom.ker (x.comp f) ↔ ∀ i, I i ≤ RingHom.ker x := by
  exact (contracted_le_ker_iff ρ f _ x fixed (reducedSum_stable ρ I transport)).trans
    (reducedSum_le_ker_iff I x)

end Q478.Desc
