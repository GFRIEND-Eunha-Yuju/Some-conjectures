import DengHolomorphicFrame
import OAI.NumberTheory.Transcendence.Geo.An.HolOs

/-! # Holomorphic frame expansion at reduced boundary germs

The analytic open complement alone only gives a section on a punctured locus.
This file records the precise algebraic condition under which its coefficient
functions extend as holomorphic germs: a germwise frame identity on the full
punctured neighbourhood, not merely a norm-growth bound. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Y Z : SchFT ℂ} {E : Set Y.X} {D : Set Z.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {ι κ : Type*} [Fintype ι]
  {V : OffOn E U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn E U) → (κ → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn E U → κ → ℂ} {u : ι → W → ℂ}
  {h : Set.MapsTo μ.pt W U}

/-- Coordinatewise pullback of the section expansion into actual punctured-neighbourhood germs. -/
def expansionGerm (y : W) : ι → κ → Germ (punctOn (μ.hom ⁻¹' E) y.val W) ℂ :=
  fun i j => ↑(fun p => u i (OffOn.base p) * v i (restrictMapOn μ E h p) j)

def outputGerm (y : W) (σ : OffOn (μ.hom ⁻¹' E) W → κ → ℂ) :
    κ → Germ (punctOn (μ.hom ⁻¹' E) y.val W) ℂ := fun j => ↑(fun p => σ p j)

/-- The finite frame combination is exactly the sum of the coefficient and frame
coordinate germs. This identity is on the punctured filter and does not presume
that either factor has a value on the divisor. -/
theorem outputGerm_eq_expansion (y : W) (σ : OffOn (μ.hom ⁻¹' E) W → κ → ℂ)
    (he : ∀ᶠ p in punctOn (μ.hom ⁻¹' E) y.val W,
      σ p = ∑ i, u i (OffOn.base p) • v i (restrictMapOn μ E h p)) :
    outputGerm y σ = fun j => ∑ i,
      (↑(fun p : OffOn (μ.hom ⁻¹' E) W => u i (OffOn.base p)) :
        Germ (punctOn (μ.hom ⁻¹' E) y.val W) ℂ) •
      (↑(fun p : OffOn (μ.hom ⁻¹' E) W => v i (restrictMapOn μ E h p) j) :
        Germ (punctOn (μ.hom ⁻¹' E) y.val W) ℂ) := by
  funext j
  simp only [outputGerm, ← Filter.Germ.coe_smul']
  change (↑(fun p => σ p j) : Germ (punctOn (μ.hom ⁻¹' E) y.val W) ℂ) =
    ∑ i, Filter.Germ.coeAddHom (punctOn (μ.hom ⁻¹' E) y.val W)
      ((fun p : OffOn (μ.hom ⁻¹' E) W => u i (OffOn.base p)) •
        (fun p : OffOn (μ.hom ⁻¹' E) W => v i (restrictMapOn μ E h p) j))
  rw [← map_sum]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [he] with p hp
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using congrFun hp j

#print axioms outputGerm_eq_expansion
end Positive.Active.Deng
end
