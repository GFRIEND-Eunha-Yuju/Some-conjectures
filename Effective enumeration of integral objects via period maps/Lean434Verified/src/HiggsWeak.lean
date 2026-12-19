import HiggsKernel

/-! # Coordinate weak positivity for singular Higgs kernels

A finite family of line-valued functionals gives a concrete dual weak
positivity datum.  The functionals are allowed to have a singular source.
Their direct-sum target is a genuine bundle, and its determinant is identified
with the product of the line targets.  This turns the datum into the
`KernelBound.into` branch without imposing local freeness on the kernel.
-/

open AlgebraicGeometry CategoryTheory Module Filter Topology
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume

namespace Positive.Active.Higgs
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X]
variable {K : ModSh.{0,0,0} X.𝒪} {r : ℕ}
local notation "η" => genericPoint X

/-- A finite line-coordinate form of dual weak positivity.

The source may be singular.  The target is a direct sum of line bundles, and
its generic-point map is required to be injective.  The inverse determinant of
the target is approximable, which is the usual ample-twist weak positivity
condition on the dual determinant.
-/
def CoordinateWeak (K : ModSh.{0,0,0} X.𝒪) (r : ℕ) : Prop :=
  ∃ (L : Fin r → X.Line) (f : ∀ i, K.Hom (L i).toMod),
    Function.Injective ((ModSh.Hom.pi f) η) ∧
      Approximable ((∏ i, L i)⁻¹)

/-- Approximability is invariant under an isomorphism of line bundles. -/
theorem approximable_of_isomorphic {A B : X.Line} (e : A.Isomorphic B)
    (h : Approximable A) : Approximable B := by
  intro L hL s
  obtain ⟨t, ht, hq⟩ := h L hL s
  exact ⟨t, ht,
    ((LineBundle.Isomorphic.refl L).mul ((e.pow s).pow t)).qEff_iff.mp hq⟩

private theorem line_vb (L : X.Line) : L.toMod.VBOfRank 1 := by
  exact ModSh.vbOfRank_of_freeAt (fun x => L.freeAt x) (by simp)

/-- Finite line coordinates produce an actual rank-`r` bundle and a generic
injection into it.  No freeness statement about `K` is used. -/
theorem KernelBound.of_coordinateWeak (h : CoordinateWeak K r) :
    KernelBound K r := by
  obtain ⟨L, f, hi, hpos⟩ := h
  let B : ModSh.{0,0,0} X.𝒪 := ModSh.pi (fun i : Fin r => (L i).toMod)
  have hB : B.VBOfRank r := by
    have h' : B.VBOfRank (∑ i : Fin r, 1) :=
      ModSh.VBOfRank.pi (fun i => line_vb (L i))
    simpa using h'
  let v : K.Hom B := ModSh.Hom.pi f
  have hv : Function.Injective (v η) := by
    exact hi
  have he : B.detLine.Isomorphic (∏ i : Fin r, L i) := by
    apply LineBundle.isomorphic_iff_equiv.mpr
    exact ⟨hB.detEquiv.symm.trans (ModSh.detPiLine L (Equiv.refl (Fin r)))⟩
  have hdet : Approximable B.detLine⁻¹ :=
    approximable_of_isomorphic he.inv.symm hpos
  exact KernelBound.into hB v hv hdet

/-- The coordinate weak positivity branch is the generic-injection branch of
`KernelBound`, with the target bundle constructed from the line coordinates. -/
theorem kernelBound_of_coordinateWeak (h : CoordinateWeak K r) :
    KernelBound K r :=
  KernelBound.of_coordinateWeak h

variable {π : X ⟶ Sp ℂ} {D : Set X} {H : X.Line} {l n : ℕ}

/-- A graded criterion whose kernel is supplied by finite line coordinates. -/
def CoordinateGradedCriterion (π : X ⟶ Sp ℂ) (D : Set X) (H : X.Line)
    (l n : ℕ) : Prop :=
  ∃ (E : ModSh.{0,0,0} X.𝒪) (C : Grading (logCotangent π D) E),
    C.Separates ∧ CoordinateWeak C.contraction.ker.mod (C.rank - n) ∧
      Approximable (C.weight ^ l / H)

/-- Coordinate weak positivity supplies the kernel bound required by
`GradedCriterion`. -/
theorem GradedCriterion.of_coordinateWeak
    (h : CoordinateGradedCriterion π D H l n) :
    GradedCriterion π D H l n := by
  obtain ⟨E, C, hs, hk, hw⟩ := h
  exact ⟨E, C, hs, KernelBound.of_coordinateWeak hk, hw⟩

end
end Positive.Active.Higgs

open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved

variable {O A Y : SchFT ℂ} {j : O ⟶ Y} {ρ : A ⟶ O}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    {H : Y.X.Line} {l : ℕ}

/-- Every active model is required to provide a graded criterion whose
singular kernel has finite line coordinates. -/
def CoordinateGradedFor (j : O ⟶ Y) (ρ : A ⟶ O)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (H : Y.X.Line) (l : ℕ) : Prop :=
  ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
    DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
      ∀ P : Split μ (Set.range j.hom)ᶜ test,
        ∃ (E : ModSh.{0,0,0} Z.X.𝒪)
          (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) P.divisor) E),
          C.Separates ∧
            Higgs.CoordinateWeak C.contraction.ker.mod (C.rank - dim Z.X) ∧
            Approximable (C.weight ^ l / (μ.hom.lineMap H))

/-- Finite line coordinates supply the kernel half of the graded criterion.
Separation and the weight approximation remain explicit inputs. -/
theorem comparison_of_coordinateWeak
    (h : CoordinateGradedFor j ρ test H l) : ComparisonFor j ρ test H l := by
  intro Z hz hsm hp w hw μ hμ hd hc hb P
  obtain ⟨E, C, hs, hk, hwg⟩ := h Z w μ hd hc hb P
  exact (Higgs.GradedCriterion.of_coordinateWeak ⟨E, C, hs, hk, hwg⟩).determinant
    (Higgs.sncn_of_dim P.crossings)

end Positive.Active

#print axioms Positive.Active.Higgs.KernelBound.of_coordinateWeak
#print axioms Positive.Active.Higgs.GradedCriterion.of_coordinateWeak
#print axioms Positive.Active.comparison_of_coordinateWeak
