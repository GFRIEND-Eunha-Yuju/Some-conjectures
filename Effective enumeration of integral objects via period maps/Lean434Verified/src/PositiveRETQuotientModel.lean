import PositiveRETBundleModel
import PositiveRETFrameFG
open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_quotient_model {R X : SchFT ℂ} [IsQuasiProjective X.π] [IsAffine X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {s t : R ⟶ X} {E G Q : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {a : G → E → E} {L : R.ratPt → E → E} {H : Subgroup G}
    {n : ℕ} {U : Fin n → Set X.ratPt} {u : ∀ i, U i → E}
    (C : RetFrameCoord U u s.pt t.pt a L H)
    (hU : SA.GoodCover Set.univ U)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g*h) x = a g (a h x))
    (ht : ∀ i j, ContinuousOn (C.tr i j) (U i ∩ U j))
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (φ : H →* Q) :
    ∃ (Z : FiberBundleCore (Fin n) X.ratPt Q) (V : SchFT ℂ) (q : V ⟶ X)
      (e : Z.TotalSpace ≃ₜ V.ratPt),
      Z.baseSet = U ∧ (∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v) ∧
      IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧
      ∀ z, q.pt (e z) = Z.proj z := by
  let tr := fun i j x => φ (C.tr i j x)
  have ht' (i j) : ContinuousOn (tr i j) (U i ∩ U j) :=
    (show Continuous φ from continuous_of_discreteTopology).comp_continuousOn (ht i j)
  have ho (i x) (hi : x ∈ U i) : tr i i x = 1 := by
    unfold tr
    rw [C.tr_one hinj h1 i x hi,map_one]
  have hmul (i j k x) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      tr j k x * tr i j x = tr i k x := by
    unfold tr
    rw [← map_mul,C.tr_mul hinj hm i j k x hi hj hk]
  let Z := retBundleCore U hU.isOpen hU.cover tr ht' ho hmul
  obtain ⟨V,q,e,hq,he,hs,hd⟩ := ret_bundle_model X hn Z
    (fun i j x v g => (mul_assoc (tr i j x) v g).symm)
  exact ⟨Z,V,q,e,rfl,fun _ _ _ _ => rfl,hq,he,hs,hd⟩

#print axioms ret_quotient_model
end Positive
