import Q474.AffineGraph
import Q474.Geometry.GraphModel
import Q474.Geometry.MonomialGraph

/-! The two counting inequalities on the common graph of a labelled family
of Laurent equations. The coefficient of the first inequality is chosen
before the approximation parameter. -/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry (Big SmoothN)

namespace Q474.Geometry
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {T X : Scheme.{0}}
  [IsIntegral T] [IsAffine T] [IsIntegral X] {n r : ℕ}
local instance groundNumberLabels : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 4800000 in
theorem labelled_graph_bound
    (π : X ⟶ Sp K) [IsProjective π] (h : SmoothN π n)
    (e : T ⟶ X) [IsOpenImmersion e] [IsDominant e] [Smooth (e ≫ π)]
    {B : X.IdealSheafData} (hb : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ)
    (f : Fin n → X.Raw) (hf : ∀ i, X.RegOn (Set.range e) (f i))
    (hu : ∀ i x, x ∈ Set.range e → IsUnit (f i x))
    (hgen : letI := π.spFn.toAlgebra
            IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤)
    (u : Fin n → T.Rawˣ) (hreg : ∀ i x, T.RegAt x (u i).val)
    (hu' : ∀ i, e.rawMap (f i) = (u i).val)
    {κ : Type} [Fintype κ] (L : X.Line) (hL : Big L) (t : κ → X.Raw)
    (ht : L.Generates t)
    {Z : Fin r → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ)
    (S : Fin r → Finset (Fin n → ℤ)) (hs : ∀ i, (S i).Nonempty)
    (c : Fin r → (Fin n → ℤ) → K) (hcoeff : ∀ i a, a ∈ S i → c i a ≠ 0)
    (hcut : ∀ i x, (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S i, (e ≫ π).spCoord (c i a) * (sectionCharacter u a).val) x})
    (g : Fin r → Γ(T, ⊤))
    (hz : ∀ (F : Type) [Field F] (z : T.pt F) (i : Fin r), z.support ∈ Set.range (j i) →
      (T.isoSpec.hom.pt z).toRingHom (g i) = 0)
    (test : FinPlace (ground K) → T.pt (ground K) → Prop)
    (hlocal : ∀ b : Γ(T, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) ((T.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∃ l : ℕ, ∀ ε : ℚ, 0 < ε →
    ∃ (C : ℤ) (E : Set T) (V₀ : Finset (FinPlace (ground K))),
      0 < C ∧ IsClosed E ∧ E ≠ Set.univ ∧
      ∀ x : T.pt K, (e ≫ π).pt x = Sp.pt (RingHom.id K) → x.support ∉ E →
      ∀ V : Finset (FinPlace (ground K)), V₀ ⊆ V → ∀ m : ℕ, 0 < m →
        let z := x.map (algebraMap K (ground K))
        let v := fun i => (T.isoSpec.hom.pt z).toRingHom (g i)
        ∀ hv : ∀ i, v i ≠ 0,
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          test w z) →
        (∑ i, projectiveHeight (fun a : ↥(S i) => x.eval (sectionCharacter u a.val).val)) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) *
              projectiveHeight (fun i => x.eval (e.rawMap (t i))))) + C) := by
  choose φ hφ hcoord hcuts using fun i =>
    monomial_graph (e ≫ π) u hreg (S i) (hs i) (c i) (hcut i)
  obtain ⟨M, p, Φ, l, hr, hv, hΦ, hA, hD, eff⟩ :=
    resolved_graph_comparison π h e hb he j hc hd hp f hf hu S φ c hcoeff
      (by simp only [hu']; exact hcoord) hcuts hgen
  have := hv.integral
  have := hv.projective
  have := hv.snc.smooth
  have := IsSeparated.of_comp p π
  refine ⟨l, fun ε hε => ?_⟩
  exact affine_graph_bound hr hΦ hφ hA hD l eff hv.birat L hL t ht ε hε
    (fun i => Set.range (j i)) g (Set.Subset.refl _) (Set.Subset.refl _) hz test hlocal

end Q474.Geometry
