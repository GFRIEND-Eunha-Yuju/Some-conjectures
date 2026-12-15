import PositiveRETClopenTorsor
open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_sigma_torsor {ι : Type} [Finite ι] (A : ι → SchFT ℂ)
    (hp : ∀ i, IsQuasiProjective (A i).π) (ha : ∀ i, IsAffine (A i).X)
    (hi : ∀ i, IrreducibleSpace (A i).X)
    (hn : ∀ i, ∀ x : (A i).X, IsDomain ((A i).X.Os x) ∧ IsIntegrallyClosed ((A i).X.Os x))
    {E G : Type} [TopologicalSpace E] [T2Space E] [Group G] [Finite G]
    (f : E → (∐ A).ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ ∐ A) (e : E ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z := by
  refine ret_clopen_torsor (∐ A) A (Sigma.ι A) hp ha hi hn
    (fun _ => inferInstance) (fun _ => inferInstance) (SFT.exists_sigmaι A) ?_ f h hf a hc h1 hm hover hfree htrans
  intro i k x hix hkx
  by_contra hne
  exact Set.disjoint_left.mp (SFT.disjoint_range_sigmaι A hne) hix hkx

#print axioms ret_sigma_torsor
end Positive

