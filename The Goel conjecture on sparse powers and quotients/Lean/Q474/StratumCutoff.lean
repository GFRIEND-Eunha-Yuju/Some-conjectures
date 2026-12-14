import Q474.ProjectedCutoff
import Q474.ProjectiveContact
import Q474.Counter.AffineContact
import Q474.Geometry.ProjectedUnits

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace Q474.Geometry
open scoped NumberField Classical

variable {K α κ : Type} [Field K] [NumberField K] [Fintype α] [Fintype κ]
    {W : Scheme.{0}} [IsIntegral W] [NoetherianSpace W] [IsAffine W]
local instance groundNumberStratum : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 2800000 in
theorem stratum_cutoff (ρ : W ⟶ Sp K) (f : α → W.Rawˣ)
    (hf : ∀ i w, W.RegAt w (f i).val)
    (test : FinPlace (ground K) → W.pt (ground K) → Prop)
    (hlocal : ∀ b : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) ((W.isoSpec.hom.pt z).toRingHom b) ≤ 1)
    (u : K) (hu : Function.Injective (fun m : ℕ => u ^ m)) (a b : ℕ) :
    letI := ρ.spFn.toAlgebra
    ∀ e : minimalDifferenceLattice (genericEquations K (fun i => W.atGen (f i).val))
        ≃ₗ[ℤ] (κ → ℤ),
    ∃ (Z : Set W) (L C : ℕ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (m : ℕ), 0 < m → ∀ z : W.pt K, ρ.pt z = Sp.pt (RingHom.id K) → z.support ∉ Z →
      (∀ w : FinPlace (ground K), w.valuation (ground K) (m : ground K) = 1 →
        test w (z.map (algebraMap K (ground K)))) →
      ∀ j : κ, z.eval (quotientUnits e f j).val = ((m : K)^a / (m : K)^b) * u^m →
        m ≤ cutoff L C := by
  let _ := ρ.spFn.toAlgebra
  intro e
  obtain ⟨X,Y,π,q,p,T,φ,hi,hp,hq,ht,hr,_,big,lift⟩ := stratum_model ρ f hf e
  have := hr.integral
  have := hr.projective
  have := hr.snc.smooth
  obtain ⟨nc,hs⟩ := snc_on_support (p ≫ π) _ hr.snc
  rw [← hs] at big
  obtain ⟨c,_,_,_,_⟩ := homogeneous_pair (p ≫ π) (vanishing (p ⁻¹' (T : Set X)ᶜ)).support _ (by rw [hs]; exact hr.snc.isClosed)
    (isClosed_empty : IsClosed (∅ : Set Y)) ∅
  have hd : ∀ y : Y, p y ∈ Set.range q → y ∉ ((vanishing (p ⁻¹' (T : Set X)ᶜ)).support : Set Y) := by
    rw [hs]
    exact fun _ hy h => h (ht hy)
  have hv := Counter.affine_boundary π p q c hd test hlocal
  have fin := eventually_cofinite.mp hv
  obtain ⟨E,L,C,hE,hn,bound⟩ := projected_cutoff (p ≫ π) _ nc big _
    _ (PSpace.generates_pull_X (p ≫ φ)) (.inr c) fin.toFinset u hu a b
  obtain ⟨Z,hZ,hz,h⟩ := lift E hE hn
  refine ⟨Z,L,C,hZ,hz,?_⟩
  intro m hm z hρ hzz htest j he
  obtain ⟨y,hy,hπ,h₁,h₂,d,hne,coord⟩ := h z hzz
  have hratio := coord (some j)
  change d * _ = z.eval (quotientUnits e f j).val at hratio
  have hone := coord none
  change d * _ = 1 at hone
  have hden := right_ne_zero_of_mul (hone.trans_ne one_ne_zero)
  rw [← hs] at h₂
  refine bound y (hπ.trans hρ) h₁ h₂ m hm ?_ (some j) none hden ?_
  · intro v hv' hvu
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv'
    exact hv' (y.map (algebraMap K (ground K))) _
      (by rw [Scheme.pt.pt_map,Scheme.pt.pt_map,hy]) (htest v hvu)
  · rw [← he, ← hratio, div_eq_mul_inv, mul_comm d, eq_inv_of_mul_eq_one_left hone]

end Q474.Geometry
