import Q474.GroundPoint
import Q474.EffectiveGap
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith

namespace Q474
noncomputable section
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π]

local instance groundNumberCut : NumberField (ground K) := NumberField.of_module_finite K _

set_option maxHeartbeats 1400000 in
theorem projected_cutoff
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (hbig : OAI.NumberTheory.Vojta.Geometry.Big
      (OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support))
    {ι : Type} [Fintype ι] (N : X.Line) (t : ι → X.Raw) (ht : N.Generates t)
    (contact : Solvers.Contact π D.support)
    (T : Finset (FinPlace (ground K))) (u : K)
    (hu : Function.Injective (fun m : ℕ => u ^ m)) (a b : ℕ) :
    ∃ (Z : Set X) (L C : ℕ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : X.pt K) (hx : π.pt x = Sp.pt (RingHom.id K)),
      x.support ∉ Z → x.support ∉ D.support →
      ∀ m : ℕ, 0 < m →
        (∀ v : FinPlace (ground K), v ∉ T → v.valuation (ground K) (m : ground K) = 1 →
          ¬ contact.hit (Comparison.schemePoint (groundPoint x hx)) v) →
        ∀ i j : ι, x.eval (t j) ≠ 0 →
          x.eval (t i) / x.eval (t j) = ((m : K)^a / (m : K)^b) * u^m →
          m ≤ cutoff L C := by
  obtain ⟨patch, hp, _⟩ := Patch.exists_mem_patch_le π (U := ⊤) (x := genericPoint X) trivial
  obtain ⟨d,c,Z,hd,hc,hZ,hn,h⟩ := rational_projected_bound π D nc hbig N t ht contact
    patch ⟨_,hp⟩
  obtain ⟨s,hs,hs'⟩ := slope_scale_exists u hu
  let B : ℝ := d * ((∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant (ground K) + c)
  obtain ⟨C,hC⟩ := exists_nat_gt (s * B)
  refine ⟨Z,s * (d+a+b),C,hZ,hn,?_⟩
  intro x hx hz he m hm hhit i j hj hr
  have H := h (groundPoint x hx) (by rwa [ground_support]) (by rwa [ground_support])
    T m hm hhit
  rw [ground_height] at H
  refine orbit_prefix (fun k => x.eval (t k)) i j hj u (m : K)
    (Nat.cast_ne_zero.mpr hm.ne') m a b hr (time_height m hm).le d B s
    (by exact_mod_cast hs) (by linarith only [hs']) _ _ ?_ hC.le ?_
  · push_cast
    exact le_rfl
  · dsimp [B]
    linarith only [H]

end
end Q474
