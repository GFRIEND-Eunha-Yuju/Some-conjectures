import Q474.Geometry.PureTime

/-! Specialize a generic Laurent relation on a stratum at all its
ground-field points, including singular ones. -/

open AlgebraicGeometry CategoryTheory

namespace Q474.Geometry

variable {K α κ : Type} [Field K] [Fintype α] [Fintype κ]
    {W : Scheme.{0}} [IsIntegral W]

theorem stratum_equation (ρ : W ⟶ Sp K) (f : α → W.Rawˣ)
    (hf : ∀ i w, W.RegAt w (f i).val) (p : (α → ℤ) →₀ K)
    (z : W.pt K) (hz : ρ.pt z = Sp.pt (RingHom.id K)) :
    letI := ρ.spFn.toAlgebra
    p ∈ genericEquations K (fun i => W.atGen (f i).val) →
    (∑ u ∈ p.support, p u * (∏ j, z.eval (f j).val ^ u j)) = 0 := by
  let _ := ρ.spFn.toAlgebra
  intro hp
  let s : W.Raw := ∑ u ∈ p.support, ρ.spCoord (p u) * (sectionCharacter f u).val
  have hs : W.RegAt z.support s := by
    change s ∈ W.regAtSubring z.support
    exact sum_mem fun u _ => (ρ.regAt_spCoord (p u) _).mul (sectionCharacter_reg f hf u _)
  have h0 : W.atGen s = 0 := by
    rw [genericEquations, LinearMap.mem_ker] at hp
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] at hp
    simp only [s, map_sum, map_mul, sectionCharacter_value]
    exact hp
  have hzero : s z.support = 0 := W.toFn_injective z.support
    (hs.toFn.trans (h0.trans (map_zero _).symm))
  have he : z.eval s = 0 := by rw [Scheme.pt.eval_def, hzero, map_zero]
  simpa only [s, map_sum, map_mul, Scheme.Hom.eval_spCoord, hz, Sp.toRingHom_pt,
    RingHom.id_apply, sectionCharacter_value] using he

theorem minimal_equation_exists {ι : Type} (I : Submodule K (ι →₀ K)) (hi : I ≠ ⊥) :
    ∃ p, MinimalSupport I p := by
  by_contra h
  apply hi
  rw [← span_minimalSupport I, show {p | MinimalSupport I p} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr (fun p hp => h ⟨p, hp⟩), Submodule.span_empty]

theorem pure_time_stratum_bound [CharZero K] (ρ : W ⟶ Sp K)
    (f : Option α → W.Rawˣ) (hf : ∀ i w, W.RegAt w (f i).val) :
    letI := ρ.spFn.toAlgebra
    let I := genericEquations K (fun i => W.atGen (f i).val)
    I ≠ ⊥ → ∀ e : minimalDifferenceLattice I ≃ₗ[ℤ] (κ → ℤ),
    (∀ j i, (e.symm (Pi.basisFun ℤ κ j)).val (some i) = 0) →
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ z : W.pt K,
      ρ.pt z = Sp.pt (RingHom.id K) → z.eval (f none).val = m → m ≤ B := by
  let _ := ρ.spFn.toAlgebra
  intro I hi e ht
  obtain ⟨p, hp⟩ := minimal_equation_exists I hi
  obtain ⟨B, hb⟩ := pure_time_bound e ht hp
  exact ⟨B, fun m hm z hz htime => hb m hm (fun i => z.eval (f i).val) htime
    (fun i => ((f (some i)).isUnit.map z.eval).ne_zero)
    (stratum_equation ρ f hf p z hz hp.1)⟩

end Q474.Geometry
