import TestTop60Cartier

/-! The oriented generator of the last term of the actual log de Rham algebra,
and the determinant ideal of a diagonal map on differentials. -/
noncomputable section
namespace Q478.Top60
open Function Module OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors
set_option autoImplicit false

variable {R : Type} [CommRing R] {d : ℕ}

/-- This works over a ring, not just at field-valued points. -/
theorem top_generator {P : Prelog R} (D : Diff P) (b : Basis (Fin d) R D.Omega) :
    Bijective (fun r : R ↦ r • D.wedge d b) := by
  let e := GA.Exterior.power R D.Omega d
  let v := exteriorPower.ιMulti R d b
  let δ := exteriorPower.alternatingMapLinearEquiv b.det
  have hδ : δ v = 1 := by simp [v, δ, Basis.det_self]
  change Bijective (fun r : R ↦ r • e v)
  constructor
  · intro r s h
    change r • e v = s • e v at h
    rw [← map_smul e r v, ← map_smul e s v] at h
    have eq := congrArg δ (e.injective h)
    simpa only [map_smul, hδ, smul_eq_mul, mul_one] using eq
  · intro z
    obtain ⟨u,rfl⟩ := e.surjective z
    let l := (LinearMap.id (R := R) (M := R)).smulRight v
    have hd : exteriorPower.ιMulti R d = l.compAlternatingMap b.det := by
      refine b.ext_alternating fun i hi ↦ ?_
      let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
      change exteriorPower.ιMulti R d (b ∘ σ) = (l.compAlternatingMap b.det) (b ∘ σ)
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
      simp [l, v, Basis.det_self]
    have hid : (LinearMap.id : (⋀[R]^d D.Omega) →ₗ[R] (⋀[R]^d D.Omega)) = l.comp δ := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro t
      simpa [δ] using DFunLike.congr_fun hd t
    refine ⟨δ u, ?_⟩
    change δ u • e v = e u
    rw [← map_smul]
    exact congrArg e (DFunLike.congr_fun hid u).symm

section
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The image ideal and both cancellations, without choosing a unit relating
local equations. This also applies to disconnected smooth schemes. -/
lemma axis_image {v : M} {w : N} (hv : Bijective (fun r : R ↦ r • v))
    (hw : Bijective (fun r : R ↦ r • w)) (f : M →ₗ[R] N) {t a : R}
    (h : f v = t • w) (ht : t ∈ R⁰) (ha : a ∈ R⁰)
    (he : Ideal.span {t} = Ideal.span {a}) :
    Injective f ∧ Injective (fun u : N ↦ a • u) ∧
      ∀ z, (∃ u, f u = z) ↔ ∃ u : N, a • u = z := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    obtain ⟨r,rfl⟩ := hv.surjective x
    obtain ⟨s,rfl⟩ := hv.surjective y
    simp only [map_smul, h, smul_smul] at hy
    rw [(mul_cancel_right_mem_nonZeroDivisors ht).mp (hw.injective hy)]
  · intro x y hy
    obtain ⟨r,rfl⟩ := hw.surjective x
    obtain ⟨s,rfl⟩ := hw.surjective y
    simp only [smul_smul] at hy
    rw [(mul_cancel_left_mem_nonZeroDivisors ha).mp (hw.injective hy)]
  · intro z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨r,rfl⟩ := hv.surjective x
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (he.le (Ideal.subset_span (Set.mem_singleton t)))
      refine ⟨(r * c) • w, ?_⟩
      simp only [map_smul, h, hc, smul_smul, mul_left_comm a r]
    · rintro ⟨x,rfl⟩
      obtain ⟨r,rfl⟩ := hw.surjective x
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (he.ge (Ideal.subset_span (Set.mem_singleton a)))
      refine ⟨(r * c) • v, ?_⟩
      simp only [map_smul, h, hc, smul_smul]
      congr 1
      ac_rfl
end

end Q478.Top60
