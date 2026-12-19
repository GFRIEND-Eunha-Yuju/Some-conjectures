import TestCone55Comparison

/-! # Proper normal models and the strict discrepancy test

The independent OAI model structure includes the induced function field
isomorphism. We produce it also in the reverse direction, so the comparison
applies to *every* model on the quotient, with the very same prime.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 5000

variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D) [IsIso p]
    (hn : X.IsNormal) (e : p ≫ πX = X.structural)
    {K : WeilDivisor X.scheme} (hK : IsDivisorOfForm X 3 (topWedge X (coords X p)) K)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))

section Models
variable {W : Scheme.{0}} (f : W ⟶ X.scheme) [IsProper f]
    (hb : Scheme.BirationalOver f (𝟙 _)) (hw : nnNormal W)

def overModel (hi : IsIntegral W) : BirationalModel X := by
  let V : ComplexVariety := ⟨W,f ≫ X.structural,hi,inferInstance,inferInstance⟩
  have hv : V.IsNormal := fun x ↦ (hw x).2
  exact makeModel (X := X) (Y := V) hv f hb rfl

include e hK hb in
theorem transport_prime (q : W ⟶ Sp D) [IsProper q]
    (b : Scheme.BirationalOver q (𝟙 _)) (eq : f ≫ p = q)
    (z : W) (hz : Order.coheight z = 1) :
    ∃ (Y : BirationalModel X) (E : PrimeDivisor Y.variety.scheme),
      Y.morphism E.1 = f z ∧
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY →
        (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E =
          (normalSquareOrder q b hw z hz : ℚ) / 2 := by
  let Y := overModel X f hb hw (normal_model_integral q b hw)
  let E : PrimeDivisor Y.variety.scheme := ⟨z,hz⟩
  refine ⟨Y,E,rfl,fun KY hy ↦ ?_⟩
  rw [discrepancy_eq X p hn e hK Y hQ hy E]
  subst q
  rfl
end Models

include e hK in
theorem lift_prime {W : Scheme.{0}} (q : W ⟶ Sp D) [IsProper q]
    (b : Scheme.BirationalOver q (𝟙 _)) (hw : nnNormal W) (z : W) (hz : Order.coheight z = 1) :
    ∃ (Y : BirationalModel X) (E : PrimeDivisor Y.variety.scheme),
      Y.morphism E.1 = inv p (q z) ∧
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY →
        (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E =
          (normalSquareOrder q b hw z hz : ℚ) / 2 :=
  transport_prime X p hn e hK hQ (q ≫ inv p) (birational_comp _ _ b) hw q b
    (by rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]) z hz

include e hK in
/-- Failure at `x` of the strict test with actual canonical divisors and the
Q-Cartier pullback is exactly the previously computed bicanonical locus. -/
theorem non_klt_iff (x : X.scheme) :
    (¬ ∀ Y : BirationalModel X, ∃ KY : WeilDivisor Y.variety.scheme,
      IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY ∧
      ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
        (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E) ↔
    p x ∈ normalNonKlt := by
  apply not_congr
  constructor
  · intro ht W q hq b hw z hz hs
    obtain ⟨Y,E,he,h⟩ := lift_prime X p hn e hK hQ q b hw z hz
    obtain ⟨KY,hy,ht'⟩ := ht Y
    have hx : Y.morphism E.1 ⤳ x := by
      rw [he]
      have hh := hs.map (inv p).continuous
      have hpx : inv p (p x) = x := by rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]; rfl
      rwa [hpx] at hh
    have hi := ht' E hx
    rw [h KY hy] at hi
    unfold normalLogDiscrepancy
    linarith
  · intro ht Y
    have := Y.proper
    obtain ⟨KY,hy⟩ := model_divisor X p hn e Y
    refine ⟨KY,hy,fun E hs ↦ ?_⟩
    have hi := ht (Y.morphism ≫ p) (birational_comp _ _ (model_birational Y)) (normal_model Y.normal)
      E.1 E.2 (hs.map p.continuous)
    rw [discrepancy_eq X p hn e hK Y hQ hy E]
    unfold normalLogDiscrepancy at hi
    linarith
