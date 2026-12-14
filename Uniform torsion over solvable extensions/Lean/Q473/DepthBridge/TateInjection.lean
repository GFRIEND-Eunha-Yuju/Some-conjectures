import Q473.Rank.Lattice

/-! The integral cokernel embeds into a finite-level kernel. -/

namespace Q473.DepthBridge

open Q473.Rank

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

/-- A reverse map with both composites equal to multiplication by p^a
induces the required injection, including when a = 0. -/
private theorem cokernel_injection_pow (F D : Module.End ℤ_[p] M) (a : ℕ)
    (hDF : ∀ x, D (F x) = (p ^ a) • x) (hFD : ∀ y, F (D y) = (p ^ a) • y)
    (hcancel : Function.Injective (fun x : M => (p ^ a) • x)) :
    ∃ f : (M ⧸ LinearMap.range F) →+ (M ⧸ multipleLattice ℤ_[p] M (p ^ a)),
      Function.Injective f ∧ ∀ z, torsionReduction (p ^ a) F (f z) = 0 := by
  have hmap : LinearMap.range F ≤ (multipleLattice ℤ_[p] M (p ^ a)).comap D := by
    rintro _ ⟨x, rfl⟩
    exact mem_multipleLattice_iff.mpr ⟨x, (hDF x).symm⟩
  let f := (LinearMap.range F).mapQ (multipleLattice ℤ_[p] M (p ^ a)) D hmap
  have hker : ∀ z, f z = 0 → z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := (LinearMap.range F).mkQ_surjective z
    change (multipleLattice ℤ_[p] M (p ^ a)).mkQ (D x) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_multipleLattice_iff] at hz
    obtain ⟨y, hy⟩ := hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨y, hcancel ?_⟩
    change (p ^ a) • F y = (p ^ a) • x
    rw [← map_nsmul, hy, hFD]
  refine ⟨f.toAddMonoidHom, ?_, ?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub]
    exact sub_eq_zero.mpr h
  · intro z
    obtain ⟨x, rfl⟩ := (LinearMap.range F).mkQ_surjective z
    change torsionReduction (p ^ a) F ((multipleLattice ℤ_[p] M (p ^ a)).mkQ (D x)) = 0
    rw [torsionReduction_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_multipleLattice_iff.mpr ⟨x, (hFD x).symm⟩

/-- Remove the p-adic unit factor of the positive integer n before descending
the reverse map to the cokernel of F. -/
theorem exists_cokernel_injection (F D : Module.End ℤ_[p] M) (n : ℕ) (hn : 0 < n)
    (hDF : ∀ x, D (F x) = n • x) (hFD : ∀ y, F (D y) = n • y)
    (hcancel : ∀ a : ℕ, Function.Injective (fun x : M => (p ^ a) • x)) :
    ∃ (a : ℕ) (f : (M ⧸ LinearMap.range F) →+ (M ⧸ multipleLattice ℤ_[p] M (p ^ a))),
      Function.Injective f ∧ ∀ z, torsionReduction (p ^ a) F (f z) = 0 := by
  have hn0 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let u := PadicInt.unitCoeff hn0
  let a := (n : ℤ_[p]).valuation
  have hfactor : (n : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ a :=
    PadicInt.unitCoeff_spec hn0
  have hscale (x : M) : (↑(u⁻¹) : ℤ_[p]) • (n • x) = (p ^ a) • x := by
    calc
      _ = (↑(u⁻¹) : ℤ_[p]) • ((n : ℤ_[p]) • x) := by rw [Nat.cast_smul_eq_nsmul]
      _ = (p ^ a) • x := by
        rw [hfactor, ← mul_smul, ← mul_assoc, Units.inv_mul, one_mul,
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  refine ⟨a, cokernel_injection_pow F ((↑(u⁻¹) : ℤ_[p]) • D) a ?_ ?_ (hcancel a)⟩
  · intro x
    rw [LinearMap.smul_apply, hDF, hscale]
  · intro y
    rw [LinearMap.smul_apply, map_smul, hFD, hscale]

end Q473.DepthBridge
