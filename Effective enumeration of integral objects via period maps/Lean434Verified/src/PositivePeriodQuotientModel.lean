import PositivePeriodQuotient

namespace Positive
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem PeriodQuotientLaws.model {J R X Q P Y : Type}
    [Group Q] [TopologicalSpace X] [TopologicalSpace Q]
    {W : J → Set X} {s t : R → X} {c : J → J → R → Q}
    (h : PeriodQuotientLaws W s t c)
    (Z : FiberBundleCore J X Q) (hZ : Z.baseSet = W)
    (e : Z.TotalSpace ≃ Y) (r : P → R) (l b : P → Y)
    (hb : ∀ x, b x = e (retBundleArrow Z s t c (r x) (e.symm (l x)))) :
    (∀ x y, s (r x) = s (r y) → t (r x) = t (r y) → l x = l y → b x = b y) ∧
    (∀ x, s (r x) = t (r x) → s (r x) = Z.proj (e.symm (l x)) → b x = l x) ∧
    (∀ x y z, t (r x) = s (r y) → s (r z) = s (r x) → t (r z) = t (r y) →
      l y = b x → l z = l x → b y = b z) := by
  refine ⟨?_,?_,?_⟩
  · intro x y es et el
    rw [hb x,hb y,el,h.bundle_endpoint Z hZ _ _ es et]
  · intro x ex hx
    rw [hb x,h.bundle_one Z hZ _ ex _ hx,e.apply_symm_apply]
  · intro x y z em es et ey ez
    rw [hb y,hb z,ey,ez,hb x,e.symm_apply_apply,h.bundle_comp Z hZ _ _ _ em es et]

#print axioms PeriodQuotientLaws.model
end Positive
