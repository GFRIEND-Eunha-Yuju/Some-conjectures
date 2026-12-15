import PositiveBigDiscrepancy
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Scheme.IdealSheafData Filter
namespace Positive
set_option maxHeartbeats 1600000

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : Y ⟶ Sp k} {D : Set Y}

theorem eff_ram_of_ideal (μ : X ⟶ Y) {m : ℕ} (h : NC π D)
    (h' : SNC (μ ≫ π) (μ ⁻¹' D)) (hx : ∃ x, μ x ∉ D)
    (hle : (boundaryIdeal D).comap μ ≤ boundaryIdeal (μ ⁻¹' D) ^ m) :
    Eff (μ.lineMap (boundaryLine D) / boundaryLine (μ ⁻¹' D) ^ m) := by
  obtain ⟨u,hu,eq,_⟩ := ((cuts_boundary h'.nc.isCartier).pow m).exists_quotient
    ((cuts_boundary h.isCartier).comap μ) (h'.nc.isCartier.pow m) hle
  obtain ⟨x,hx⟩ := hx
  refine ⟨u,hu,x,?_⟩
  have ht := (((cuts_boundary h.isCartier).comap μ).isUnit_iff (x := x)).mpr
    (fun hx' => hx ((mem_support_boundaryIdeal h.isClosed).mp
      ((mem_support_comap _ _ _).mp hx')))
  rw [← eq, Pi.mul_apply] at ht
  exact (IsUnit.mul_iff.mp ht).2

theorem eventually_big_ram [Smooth π] [IsIntegral Y] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (h : NC π D) (hb : Big (logCanonical π D)) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∀ {Z : Scheme.{0}} [IsIntegral Z] [CompactSpace Z] [QuasiSeparatedSpace Z]
        (μ : Z ⟶ Y) [IsDominant μ],
        (letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn Z.Fn) →
        SNC (μ ≫ π) (μ ⁻¹' D) → (∃ x, μ.EtaleAt x) → (∃ x, μ x ∉ D) →
        (boundaryIdeal D).comap μ ≤ boundaryIdeal (μ ⁻¹' D) ^ m →
        Big (canonical (μ ≫ π)) := by
  filter_upwards [eventually_big_discrepancy h hb] with m hm
  refine ⟨hm.1,?_⟩
  intro Z _ _ _ μ _ halg h' he hx hle
  exact hm.2 μ halg h' he (eff_ram_of_ideal μ h h' hx hle)

#print axioms eff_ram_of_ideal
#print axioms eventually_big_ram
end Positive
