import PositiveBigLog
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Filter
namespace Positive
set_option maxHeartbeats 1600000

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : Y ⟶ Sp k}
    [Smooth π] {D : Set Y}

theorem eff_log_discrepancy (μ : X ⟶ Y) [PreconnectedSpace Y] [PreconnectedSpace X]
    (h : NC π D) (h' : SNC (μ ≫ π) (μ ⁻¹' D)) (he : ∃ x, μ.EtaleAt x) :
    Eff (logCanonical (μ ≫ π) (μ ⁻¹' D) / μ.lineMap (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s,hs,hu⟩ := h.discrepancy μ h'.nc (constRdim _) (constRdim _)
  obtain ⟨x,hx⟩ := he
  exact ⟨s,hs,x,hu x hx⟩

variable [IsIntegral Y] [CompactSpace Y] [QuasiSeparatedSpace Y]

theorem big_of_log_discrepancy [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    {m : ℕ} (hm : 0 < m) (hb : Big (logCanonical π D ^ m / boundaryLine D))
    (μ : X ⟶ Y) [IsDominant μ]
    (halg : letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn)
    (h : NC π D) (h' : SNC (μ ≫ π) (μ ⁻¹' D)) (he : ∃ x, μ.EtaleAt x)
    (hram : Eff (μ.lineMap (boundaryLine D) / boundaryLine (μ ⁻¹' D) ^ m)) :
    Big (canonical (μ ≫ π)) :=
  big_log_of_eff hm hb μ halg (K := canonical (μ ≫ π)) (B := boundaryLine (μ ⁻¹' D))
    (eff_log_discrepancy μ h h' he) hram

theorem eventually_big_discrepancy (h : NC π D) (hb : Big (logCanonical π D)) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∀ {Z : Scheme.{0}} [IsIntegral Z] [CompactSpace Z] [QuasiSeparatedSpace Z]
        (μ : Z ⟶ Y) [IsDominant μ],
        (letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn Z.Fn) →
        SNC (μ ≫ π) (μ ⁻¹' D) → (∃ x, μ.EtaleAt x) →
        Eff (μ.lineMap (boundaryLine D) / boundaryLine (μ ⁻¹' D) ^ m) →
        Big (canonical (μ ≫ π)) := by
  filter_upwards [eventually_big_log hb (boundaryLine D)] with m hm
  refine ⟨hm.1,?_⟩
  intro Z _ _ _ μ _ halg h' he hram
  exact big_of_log_discrepancy hm.1 hm.2.1 μ halg h h' he hram

#print axioms eff_log_discrepancy
#print axioms big_of_log_discrepancy
#print axioms eventually_big_discrepancy
end Positive
