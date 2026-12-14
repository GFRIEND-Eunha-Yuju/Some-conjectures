import Q474.StratumCutoff
import Q474.Geometry.OrbitCharacter

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace Q474.Geometry
open scoped NumberField Classical

variable {K α κ : Type} [Field K] [NumberField K] [Fintype α] [Fintype κ]
    {W : Scheme.{0}} [IsIntegral W] [NoetherianSpace W] [IsAffine W]
local instance groundNumberStratumBound : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 1400000 in
theorem stratum_bound (ρ : W ⟶ Sp K) (f : Option α → W.Rawˣ)
    (hf : ∀ i w, W.RegAt w (f i).val)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (test : FinPlace (ground K) → W.pt (ground K) → Prop)
    (hlocal : ∀ b : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) ((W.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    letI := ρ.spFn.toAlgebra
    genericEquations K (fun i => W.atGen (f i).val) ≠ ⊥ →
    ∃ (Z : Set W) (B : ℕ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (m : ℕ), 0 < m → ∀ z : W.pt K, ρ.pt z = Sp.pt (RingHom.id K) → z.support ∉ Z →
      (∀ w : FinPlace (ground K), w.valuation (ground K) (m : ground K) = 1 →
        test w (z.map (algebraMap K (ground K)))) →
      z.eval (f none).val = m → (∀ i, z.eval (f (some i)).val = g i ^ m) → m ≤ B := by
  let _ := ρ.spFn.toAlgebra
  intro hI
  let e := (Module.finBasis ℤ
    (minimalDifferenceLattice (genericEquations K (fun i => W.atGen (f i).val)))).equivFun
  rcases stratum_character_cases ρ f hf g hg hind hI e with
      ⟨B,h⟩ | ⟨j,u,a,b,hu,h⟩
  · exact ⟨∅,B,isClosed_empty,Set.empty_ne_univ,fun m hm z hz _ _ ht _ => h m hm z hz ht⟩
  · obtain ⟨Z,L,C,hZ,hn,hc⟩ := stratum_cutoff ρ f hf test hlocal u hu a b e
    exact ⟨Z,cutoff L C,hZ,hn,fun m hm z hz hs ht htime hv =>
      hc m hm z hz hs ht j (h m hm z htime hv)⟩

end Q474.Geometry
