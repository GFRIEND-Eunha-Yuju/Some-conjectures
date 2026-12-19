import TestEtale53Fibre

/-! # Étale local quotient singularities

The resolution of the étale neighbourhood is built over the actual pullback
of the prescribed good open. Only the point of this neighbourhood is chosen;
the point of the possibly ramified finite cover is obtained in the proof.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X A B I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}

/-- Neither a resolution nor a comparison on the étale chart is input. -/
theorem etale_quotient_fibre (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsAffine B] (j : B ⟶ X) [Etale j] (x : (j ≫ π).An s₀)
    (r : A ⟶ B) [IsFinite r] [Surjective r] [Smooth (r ≫ j ≫ π)]
    {G : Type} [Finite G] (D : G → End A) (base : ∀ k, D k ≫ r = r)
    (per : ∀ k, ∃ N : ℕ, 0 < N ∧ D k ^ N = 1)
    (orb : ∀ a b : (r ≫ j ≫ π).An s₀, r.pt a.val = r.pt b.val → ∃ k, (D k).pt a.val = b.val) :
    let y := j.an (π' := π) rfl x
    _root_.IsConnected (p.an hp.over ⁻¹' {y}) ∧ VanishingLoops (p.an hp.over ⁻¹' {y}) := by
  have : IsAffine A := isAffine_of_isAffineHom r
  have : IsQuasiProjective (j ≫ π) := IsQuasiProjective.of_affine _
  have : IsQuasiProjective (r ≫ j ≫ π) := IsQuasiProjective.of_affine _
  have si : Smooth (i ≫ π) := by rw [← hp.comm,Category.assoc,hp.over]; infer_instance
  have sm : Smooth (pullback.snd i j ≫ j ≫ π) := by
    rw [← Category.assoc,← pullback.condition,Category.assoc]; infer_instance
  have dn : DenseRange (pullback.snd i j) := by
    rw [DenseRange,IsOpenImmersion.range_pullbackSnd]
    exact (show Dense (range i) from hd).preimage j.isOpenMap
  obtain ⟨Q,q,hq,_⟩ := resolve_open (pullback.snd i j) (j ≫ π) sm dn
  have sur : Function.Surjective (r.an (s := s₀) (π' := j ≫ π) rfl) :=
    fun z ↦ (r.mem_range_an rfl z).mpr (r.surjective _)
  obtain ⟨t,ht⟩ := sur x
  have cf := quotient_fibre r D hq dn t base per orb
  dsimp only at cf
  rw [ht] at cf
  exact fibre_of_etale_fibre hp hd j x hq dn cf.1 cf.2

/-- The full original comparison. Only singular points need charts, and
there is no uniformity assumption on the cover or the transformations. -/
theorem comparison_of_quotients (hp : P.Resolves i π p) (hd : DenseRange i)
    (charts : ∀ x : π.An s₀, x.val.support ∉ π.smoothLocus →
      ∃ (B A : Scheme.{0}) (_ : IsAffine B) (j : B ⟶ X) (_ : Etale j) (y : (j ≫ π).An s₀)
        (r : A ⟶ B) (_ : IsFinite r) (_ : Surjective r) (_ : Smooth (r ≫ j ≫ π))
        (G : Type) (_ : Finite G) (D : G → End A), j.an (π' := π) rfl y = x ∧
        (∀ k, D k ≫ r = r) ∧ (∀ k, ∃ N : ℕ, 0 < N ∧ D k ^ N = 1) ∧
        ∀ a b : (r ≫ j ≫ π).An s₀, r.pt a.val = r.pt b.val → ∃ k, (D k).pt a.val = b.val) :
    ExceptionalComparison i hp.over s₀ := by
  apply (exceptionalComparison_iff_fibre_loops hp hd).mpr
  intro x _
  by_cases hx : x.val.support ∈ π.smoothLocus
  · exact smooth_fibre hp hd x hx
  obtain ⟨B,A,ab,j,ej,y,r,fr,sr,sm,G,fg,D,rfl,base,per,orb⟩ := charts x hx
  exact etale_quotient_fibre hp hd j y r D base per orb

#print axioms etale_quotient_fibre
#print axioms comparison_of_quotients
end Positive.TheoremSix.Etale53
