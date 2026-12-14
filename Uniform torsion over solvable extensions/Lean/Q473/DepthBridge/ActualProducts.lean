import Q473.DepthBridge.ChangeEnds
import Q473.DepthBridge.BinaryMaps
import Q473.DepthBridge.FinitePowers
import Q473.Variety.ClosureChange
import Q473.Main.SolvableExtensions

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge Q473.Main

private def twoLayer {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) : ↥(division X 2) ≃ ↥(division Y 2) where
  toFun x := ⟨e x.val, by
    change (2 : ℕ) • e x.val = 0
    rw [← map_nsmul, show (2 : ℕ) • x.val = 0 from x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change (2 : ℕ) • e.symm y.val = 0
    rw [← map_nsmul, show (2 : ℕ) • y.val = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

theorem baseChange_of_comparison (h : IntegralComparison)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) (hF : FiniteDimensional K F) :
    Nonempty (BaseChangePoints A F) := by
  let : NumberField F := NumberField.of_module_finite K F
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap F)
  let e : geometricSpec K ≅ (Over.map (baseSpecMap F)).obj (geometricSpec ↥F) := closureIso F
  let pts := B.geometricPoints e
  refine ⟨⟨B.variety, ?_, pts, ?_, B.geometric e⟩⟩
  · obtain ⟨i, ⟨a⟩⟩ := h.complex A
    obtain ⟨j, ⟨b⟩⟩ := h.complex B.variety
    have hc := Nat.card_congr (twoLayer pts)
    rw [(B.variety.division_card_eq j b 2 (by decide)).2,
      (A.division_card_eq i a 2 (by decide)).2] at hc
    have := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective hc
    omega
  · intro σ
    obtain ⟨τ, hτ, he⟩ := closureIso_action F σ
    refine ⟨τ, hτ, fun x => ?_⟩
    change A.restrict e.hom
      (B.eval _ (B.variety.restrict (specAction σ) x)) =
        A.restrict (specAction (show Field.absoluteGaloisGroup K from τ))
          (A.restrict e.hom (B.eval _ x))
    have he' : e.hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
        specAction (show Field.absoluteGaloisGroup K from τ) ≫ e.hom := he
    rw [B.natural, ← A.restrict_comp, ← A.restrict_comp, he']

theorem products_of_comparison (h : IntegralComparison) : ProductGeometry :=
  productGeometry_of_binary (fun A F hf => baseChange_of_comparison h A F hf)
    (fun A B => binaryProduct_of_comparison A B (fun C => h.complex C))

end Q473.DepthBridge
