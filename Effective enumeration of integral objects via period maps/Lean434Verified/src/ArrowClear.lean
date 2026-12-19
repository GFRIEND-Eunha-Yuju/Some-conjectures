import ArrowResidue
import InertiaLocalization

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 4000000

variable {K E A : Type} [Field K] [Field E] [Algebra K E]
    [NumberField K] [NumberField E] [IsGalois K E]
    [CommRing A] [Algebra (𝓞 K) A]

theorem cleared_arrow_coordinate (w : Ideal (𝓞 E)) [hw : w.IsPrime]
    (d : 𝓞 K) (hd : algebraMap (𝓞 K) (𝓞 E) d ∉ w)
    {B : Type} [CommRing B] [Algebra (𝓞 K) B] [IsLocalization.Away d B]
    [Algebra B A] [IsScalarTower (𝓞 K) B A] [Algebra.IsIntegral B A]
    (φ : A →ₐ[𝓞 K] E) (a : A) :
    integralAt w (φ a) := by
  obtain ⟨⟨m, n, hn⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers d) a (Algebra.IsIntegral.isIntegral (R := B) a)
  change IsIntegral (𝓞 K) (m • a) at hm
  rw [Algebra.smul_def] at hm
  have hi := hm.map φ
  rw [map_mul, φ.commutes] at hi
  have hi' : IsIntegral ℤ (algebraMap (𝓞 K) E m * φ a) := isIntegral_trans (R := ℤ) _ hi
  refine ⟨algebraMap (𝓞 K) (𝓞 E) m, ?_, ⟨_, hi'⟩, ?_⟩
  · rw [← hn, map_pow]
    exact fun h => hd (hw.mem_of_pow_mem n h)
  · rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E]
    rfl

#print axioms cleared_arrow_coordinate
end Q478.External


