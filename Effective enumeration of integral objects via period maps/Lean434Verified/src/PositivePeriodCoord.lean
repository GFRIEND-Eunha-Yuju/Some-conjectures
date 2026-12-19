import ExtraHodgeJoint
open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X]

abbrev PeriodCoord (G E M : Type) [Group G] [MulAction G D]
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M] (U : I → Set X) (f : I → X → D) :=
  ∀ i, M ≃ₗ[ℝ] centralSpace ℝ E (chartFixers G ((U i).restrict (f i)))

variable {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)

def representsChange (i j : I) (g : G) (b : M ≃ₗ[ℝ] M) : Prop :=
  ∀ v, (B j (b v)).val = conjugateLinear g (B i v).val

theorem change_comp {i j k : I} {a b c : G} {A B' C : M ≃ₗ[ℝ] M}
    (ha : representsChange B i j a A) (hb : representsChange B j k b B')
    (hc : representsChange B i k c C)
    (hf : chartContinuation G ((U i).restrict (f i)))
    {Y : Type} [TopologicalSpace Y] [Nonempty Y] {p : Y → U i}
    (hp : IsOpenMap p) (h : ∀ y, b • (a • f i (p y).val) = c • f i (p y).val) :
    B' * A = C := by
  apply LinearEquiv.ext
  intro v
  apply (B k).injective
  apply Subtype.ext
  change (B k (B' (A v))).val = (B k (C v)).val
  rw [hb,ha,hc]
  exact linear_chart_cocycle hf hp h (B i v)

theorem change_one {i : I} : representsChange B i i 1 1 := by
  intro v
  apply LinearMap.ext
  intro x
  change (B i v).val x = conjugateMap (1 : G) (B i v).val x
  simp [conjugateMap]

end
end Positive
