import OAI.NumberTheory.Transcendence.Geo.Blowup.Basic
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume

/-! The complete base ideal and division of the entire linear system, including
    on the exceptional locus. No finite basis or choice of independent sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
namespace Positive.Active.Deng.LinearPart55
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X Z : Scheme.{0}} (L : X.Line)

/-- Index by actual regular sections, with no quotient by scalar multiples. -/
abbrev System := {s : X.Raw // L.Reg s}

/-- Sum of the section ideals with their multiplicities, not their radicals. -/
def baseIdeal : X.IdealSheafData :=
  ⨆ s : System L, (exists_ideal_line s.property).choose

theorem stalk_baseIdeal (x : X) :
    (baseIdeal L).stalk x = Ideal.span (Set.range fun s : System L ↦ s.val x) := by
  rw [baseIdeal, stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun s ↦ (exists_ideal_line s.property).choose_spec x

theorem unit_of_section (s : System L) {x : X} (hu : IsUnit (s.val x)) :
    (baseIdeal L).stalk x = ⊤ := by
  rw [stalk_baseIdeal]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩) hu

variable (t : Z ⟶ X)

theorem stalk_pull_baseIdeal (z : Z) :
    ((baseIdeal L).comap t).stalk z =
      Ideal.span (Set.range fun s : System L ↦ t.rawMap s.val z) := by
  rw [stalk_comap, stalk_baseIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

/-- Once the total base ideal is Cartier, every pulled section is divisible by
    its canonical section. The *same* divided family generates the residual line. -/
theorem divide_system (hc : ((baseIdeal L).comap t).IsCartier) :
    ∃ q : System L → Z.Raw,
      (t.lineMap L / cartierLine ((baseIdeal L).comap t)).Generates q ∧
      ∀ s, cartierSection ((baseIdeal L).comap t) * q s = t.rawMap s.val := by
  let I := (baseIdeal L).comap t
  have he := cuts_cartier hc
  have hd (s : System L) (z : Z) : cartierSection I z ∣ t.rawMap s.val z := by
    apply Ideal.mem_span_singleton.mp
    rw [← he.stalk, stalk_pull_baseIdeal]
    exact Ideal.subset_span ⟨s, rfl⟩
  choose q hq using hd
  have eq (s : System L) : cartierSection I * q s = t.rawMap s.val :=
    funext fun z ↦ (hq s z).symm
  refine ⟨q, ⟨fun s ↦ ?_, fun z ↦ ?_⟩, eq⟩
  · apply he.reg.div (he.regular hc)
    rw [mul_div_cancel, eq]
    exact s.property.pull t
  · have hs : (⨆ s : System L, Ideal.span {t.rawMap s.val z}) = I.stalk z := by
      rw [show I = (baseIdeal L).comap t from rfl, stalk_pull_baseIdeal,
        Ideal.span_range_eq_iSup]
    obtain ⟨s, hs'⟩ := (hc.principal z).le_of_iSup
      (fun s : System L ↦ Ideal.span {t.rawMap s.val z}) hs
    refine ⟨s, (span_le_mul_iff (he.regular hc z)).mp ?_⟩
    rw [← he.stalk, ← hq s z]
    exact hs'

end Positive.Active.Deng.LinearPart55
end
