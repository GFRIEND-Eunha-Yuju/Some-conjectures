import PositivePeriodGerm
import PositivePeriodLocal
open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 4300000
variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)
  {R : Type} [TopologicalSpace R] (s t : R → X) (e : X → R)

theorem period_cocycle [TopologicalSpace (M ≃ₗ[ℝ] M)]
    (ho : ∀ i, IsOpen (U i)) (hs : Continuous s) (ht : Continuous t)
    (hs' : IsOpenMap s) (he : Continuous e)
    (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (hf : ∀ i, chartContinuation G ((U i).restrict (f i)))
    (h : ∀ i j r, s r ∈ U i → t r ∈ U j → ∃ A, periodGerm B i j s t r A) :
    ∃ (tr : I → I → X → M ≃ₗ[ℝ] M) (c : I → I → R → M ≃ₗ[ℝ] M),
      (∀ i j, ContinuousOn (tr i j) (U i ∩ U j)) ∧
      (∀ i x, x ∈ U i → tr i i x = 1) ∧
      (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → tr j k x * tr i j x = tr i k x) ∧
      (∀ i j, ContinuousOn (c i j) (s ⁻¹' U i ∩ t ⁻¹' U j)) ∧
      (∀ i j i' j' r, s r ∈ U i → t r ∈ U j → s r ∈ U i' → t r ∈ U j' →
        c i' j' r * tr i i' (s r) = tr j j' (t r) * c i j r) ∧
      (∀ i x, x ∈ U i → c i i (e x) = 1) ∧
      ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm B i j s t r (c i j r) := by
  have aux (i j : I) : ∃ c : R → M ≃ₗ[ℝ] M,
      ContinuousOn c (s ⁻¹' U i ∩ t ⁻¹' U j) ∧
      ∀ r ∈ s ⁻¹' U i ∩ t ⁻¹' U j, periodGerm B i j s t r (c r) := by
    apply period_change_local B (hf i) hs' (((ho i).preimage hs).inter ((ho j).preimage ht))
      (fun _ hr => hr.1)
    intro r hr
    obtain ⟨A,g,hg,ha⟩ := h i j r hr.1 hr.2
    exact ⟨g,A,hg,ha⟩
  choose c hc hg using aux
  let tr := fun i j => c i j ∘ e
  have trG (i j x) (hi : x ∈ U i) (hj : x ∈ U j) :
      periodGerm B i j id id x (tr i j x) := by
    have a := period_germ_pull B (he.continuousAt (x := x))
      (hg i j (e x) ⟨by change s (e x) ∈ U i; rwa [es],by change t (e x) ∈ U j; rwa [et]⟩)
    rwa [show s ∘ e = id from funext es,show t ∘ e = id from funext et] at a
  have one (i x) (hi : x ∈ U i) : tr i i x = 1 :=
    period_germ_unique B (hf i) (show IsOpenMap (@id X) from fun S hS => by simpa using hS) hi (ho i) (trG i i x hi hi)
      ⟨1,Eventually.of_forall (fun _ => one_smul _ _),change_one B⟩
  refine ⟨tr,c,?_,one,?_,hc,?_,one,fun i j r hi hj => hg i j r ⟨hi,hj⟩⟩
  · intro i j
    exact (hc i j).comp he.continuousOn (fun x hx => by
      change s (e x) ∈ U i ∧ t (e x) ∈ U j
      rw [es,et]; exact hx)
  · intro i j k x hi hj hk
    exact period_germ_unique B (hf i) (show IsOpenMap (@id X) from fun S hS => by simpa using hS) hi (ho i)
      (period_germ_comp B (trG i j x hi hj) (trG j k x hj hk)) (trG i k x hi hk)
  · intro i j i' j' r hi hj hi' hj'
    exact period_germ_unique B (hf i) hs' hi (ho i)
      (period_germ_comp B (period_germ_pull B hs.continuousAt (trG i i' _ hi hi'))
        (hg i' j' r ⟨hi',hj'⟩))
      (period_germ_comp B (hg i j r ⟨hi,hj⟩)
        (period_germ_pull B ht.continuousAt (trG j j' _ hj hj')))

#print axioms period_cocycle
end
end Positive
