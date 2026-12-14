import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Ring.Aut

/-! Section 7. Lift field automorphisms to the generated exponent group. -/

namespace Q474.Counter

variable {Γ K ι G : Type*} [CommGroup Γ] [Field K] [Group G]
    (χ : Γ →* Kˣ) (g : ι → Γ) (σ : G →* (K ≃+* K))
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hstable : ∀ s : G, ∀ i : ι, ∃ j : ι, σ s (χ (g i) : K) = (χ (g j) : K))

include hgen hstable in
/-- Stability of the generators implies stability of the entire image. -/
theorem exists_lift (s : G) (x : Γ) :
    ∃ y : Γ, σ s (χ x : K) = (χ y : K) := by
  have hx : x ∈ Subgroup.closure (Set.range g) := by rw [hgen]; exact Subgroup.mem_top _
  refine Subgroup.closure_induction
    (p := fun a _ => ∃ b : Γ, σ s (χ a : K) = (χ b : K)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hstable s i
    exact ⟨g j, hj⟩
  · exact ⟨1, by simp⟩
  · rintro a b _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by simp only [map_mul, Units.val_mul, hu, hv]⟩
  · rintro a _ ⟨u, hu⟩
    exact ⟨u⁻¹, by simp only [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hu]⟩

variable (hinj : Function.Injective χ)

/-- Transport the automorphisms through the faithful character. -/
@[instance_reducible] noncomputable def liftAction : DistribMulAction G (Additive Γ) := by
  let act (s : G) (x : Additive Γ) : Additive Γ :=
    Additive.ofMul (Classical.choose (exists_lift χ g σ hgen hstable s x.toMul))
  have spec (s : G) (x : Additive Γ) :
      (χ (act s x).toMul : K) = σ s (χ x.toMul : K) :=
    (Classical.choose_spec (exists_lift χ g σ hgen hstable s x.toMul)).symm
  have reflect {x y : Additive Γ} (h : (χ x.toMul : K) = (χ y.toMul : K)) : x = y :=
    Additive.toMul.injective (hinj (Units.ext h))
  exact {
    smul := act
    one_smul := by
      intro x
      change act 1 x = x
      apply reflect
      rw [spec, map_one, RingAut.one_apply]
    mul_smul := by
      intro s t x
      change act (s * t) x = act s (act t x)
      apply reflect
      rw [spec, spec, spec, map_mul, RingAut.mul_apply]
    smul_zero := by
      intro s
      change act s 0 = 0
      apply reflect
      rw [spec]
      simp
    smul_add := by
      intro s x y
      change act s (x + y) = act s x + act s y
      apply reflect
      rw [spec]
      change σ s (χ (x.toMul * y.toMul) : K) =
        (χ ((act s x).toMul * (act s y).toMul) : K)
      simp only [map_mul, Units.val_mul, spec]
  }

theorem liftAction_spec (s : G) (x : Additive Γ) :
    letI := liftAction χ g σ hgen hstable hinj
    σ s (χ x.toMul : K) = (χ (s • x).toMul : K) := by
  exact Classical.choose_spec (exists_lift χ g σ hgen hstable s x.toMul)

end Q474.Counter
