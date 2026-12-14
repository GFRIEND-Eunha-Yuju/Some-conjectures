import Q473.Limit.Padic

/-! Congruence, closed fibers and separation for the standard Tate lattice. -/

namespace Q473.Limit

variable (p : ℕ) [Fact p.Prime]

theorem padicInt_reduction_eq_iff (k : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔
      ∃ t : ℤ_[p], (x : ℚ_[p]) = (y : ℚ_[p]) + (p : ℚ_[p]) ^ k * (t : ℚ_[p]) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h : ((x - y : ℤ_[p]) : ℚ_[p]) = (((p : ℤ_[p]) ^ k * t : ℤ_[p]) : ℚ_[p]) :=
      congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ht
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h
    rw [← h, add_comm, sub_add_cancel]
  · rintro ⟨t, ht⟩
    refine ⟨t, PadicInt.ext ?_⟩
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      ht, add_sub_cancel_left]

variable (ι : Type*) [Fintype ι]

/-- Coordinatewise reduction modulo the indicated power of p. -/
noncomputable def padicReduction (k : ℕ) (x : ↥(padicLattice p ι)) : ι → ZMod (p ^ k) :=
  fun i => PadicInt.toZModPow k ((padicLatticeEquiv p ι).symm x i)

theorem padicReduction_eq_iff (k : ℕ) (x y : ↥(padicLattice p ι)) :
    padicReduction p ι k x = padicReduction p ι k y ↔
      ∃ t ∈ padicLattice p ι, x.val = y.val + (p : ℚ_[p]) ^ k • t := by
  constructor
  · intro h
    have hcoord (i : ι) : ∃ t : ℤ_[p],
        x.val i = y.val i + (p : ℚ_[p]) ^ k * (t : ℚ_[p]) :=
      (padicInt_reduction_eq_iff p k ((padicLatticeEquiv p ι).symm x i)
        ((padicLatticeEquiv p ι).symm y i)).mp (congrFun h i)
    choose t ht using hcoord
    exact ⟨(padicLatticeEquiv p ι t).val, (padicLatticeEquiv p ι t).property, funext ht⟩
  · rintro ⟨t, ht, h⟩
    funext i
    apply (padicInt_reduction_eq_iff p k ((padicLatticeEquiv p ι).symm x i)
      ((padicLatticeEquiv p ι).symm y i)).mpr
    exact ⟨(padicLatticeEquiv p ι).symm ⟨t, ht⟩ i, congrFun h i⟩

theorem padicReduction_ext (x y : ↥(padicLattice p ι))
    (h : ∀ k : ℕ, padicReduction p ι k x = padicReduction p ι k y) : x = y := by
  apply (padicLatticeEquiv p ι).symm.injective
  funext i
  exact PadicInt.ext_of_toZModPow.mp (fun k => congrFun (h k) i)

/-- A nonempty fiber is the preimage of a compact translate. -/
theorem isClosed_padicReduction_fiber (k : ℕ) (z : ι → ZMod (p ^ k)) :
    IsClosed {x | padicReduction p ι k x = z} := by
  by_cases hz : ∃ y, padicReduction p ι k y = z
  · obtain ⟨y, rfl⟩ := hz
    have heq : {x | padicReduction p ι k x = padicReduction p ι k y} =
        (Subtype.val : ↥(padicLattice p ι) → (ι → ℚ_[p])) ⁻¹'
          ((fun t => y.val + (p : ℚ_[p]) ^ k • t) '' padicLattice p ι) := by
      ext x
      rw [Set.mem_setOf_eq, padicReduction_eq_iff]
      exact ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩, fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩⟩
    rw [heq]
    have hT : IsCompact (padicLattice p ι) := isCompact_closedBall _ _
    have hc : Continuous (fun t : ι → ℚ_[p] => y.val + (p : ℚ_[p]) ^ k • t) :=
      by fun_prop
    exact (hT.image hc).isClosed.preimage continuous_subtype_val
  · have heq : {x | padicReduction p ι k x = z} = ∅ := by
      ext x
      exact ⟨fun hx => (hz ⟨x, hx⟩).elim, fun hx => False.elim hx⟩
    rw [heq]
    exact isClosed_empty

end Q473.Limit
