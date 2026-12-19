import PositiveRETActionRing
import PositiveRETFree
import PositiveRETRatFree
import PositiveRETAffEtale

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem ret_affine_criterion {B N : SchFT ℂ} [IsAffine B.X] [IsAffine N.X]
    {G : Type} [Group G] [Fintype G] (q : B ⟶ N) (b : G → (B ⟶ B))
    (h1 : b 1 = 𝟙 B) (hm : ∀ g h, b (g * h) = b h ≫ b g)
    (hp : ∀ g, b g ≫ q = q)
    (hfree : ∀ g (x : B.ratPt), (b g).pt x = x → g = 1)
    (hinj : Function.Injective q.hom.appTop.hom)
    (hfix : ∀ x : Γ(B.X, ⊤), (∀ g, (b g).hom.appTop x = x) →
      ∃ a : Γ(N.X, ⊤), q.hom.appTop a = x) : Etale q.hom := by
  letI := q.hom.appTop.hom.toAlgebra
  letI := (Sp.pre (B.X.isoSpec.inv ≫ B.π)).toAlgebra
  have hft : Algebra.FiniteType ℂ Γ(B.X, ⊤) :=
    RingHom.finiteType_algebraMap.mp
      (show (Sp.pre (B.X.isoSpec.inv ≫ B.π)).FiniteType from
        (show LocallyOfFiniteType (Sp.map (Sp.pre (B.X.isoSpec.inv ≫ B.π))) ↔ _ from
          HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
            (by rw [Sp.map_pre]; infer_instance))
  obtain ⟨σ,hσ⟩ := ret_action_ring_sft q b h1 hm hp
  have hf (p : Γ(B.X, ⊤) →ₐ[ℂ] ℂ) (g : G) (hg : ∀ x, p (σ g x) = p x) : g = 1 := by
    obtain ⟨y,hy⟩ := ret_rat_free B (b g⁻¹) p (fun x => by simpa only [hσ] using hg x)
    exact inv_eq_one.mp (hfree g⁻¹ y hy)
  have hu : IsUnit (Fintype.card G : Γ(N.X, ⊤)) := by
    have hc : IsUnit (Fintype.card G : ℂ) :=
      isUnit_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero (α := G))
    simpa only [map_natCast] using hc.map (Sp.pre (N.X.isoSpec.inv ≫ N.π))
  have he := ret_finite_etale σ hinj (fun x hx => hfix x (fun g => by
    have hg := hx g⁻¹
    rwa [hσ,inv_inv] at hg)) hu (ret_free_coprime σ hf)
  exact ret_aff_etale q.hom he.2

#print axioms ret_affine_criterion
end Positive
