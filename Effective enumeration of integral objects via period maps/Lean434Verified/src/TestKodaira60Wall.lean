import TestKodaira60Relative
import TestWall58Obstruction
import TestCone55Models
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-! Untwisted vanishing on the original model and cover in degrees at least
`dim X`. In particular a bad wall comparison can only occur in degrees
`1, ..., dim X - 1`, independent of the chosen projective embedding. -/
noncomputable section
namespace Q478.Kodaira60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase OAI.NumberTheory.Vojta.Geometry
open Q478.Wall58 Q478.Principal58 Q478.TheoremSeven.Cone55 Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} (Y : BirationalModel X) {x : X.scheme} {d : ℕ}

private lemma height_generic (dim : topologicalKrullDim X.scheme = d) :
    Order.height (genericPoint Y.variety.scheme) ≤ d := by
  have := Y.proper
  obtain ⟨V,i,oi,di,oj,dj⟩ := birat_of_over Y.morphism (model_birational Y)
  obtain ⟨z⟩ := i.denseRange.nonempty
  obtain ⟨v,e⟩ := (genericPoint_specializes (i z)).mem_open
    i.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  rw [← e, Y.variety.structural.height_eq_of_isOpenImmersion i,
    ← X.structural.height_eq_of_isOpenImmersion (i ≫ Y.morphism)]
  exact WithBot.coe_le_coe.mp ((Scheme.height_le_dim _).trans dim.le)

variable [IsAffine X.scheme] [IsProjective Y.morphism]
  (hx : genericPoint X.scheme ≠ x) (dim : topologicalKrullDim X.scheme = d)
include hx dim

/-- Even ramified finite covers are allowed here. -/
theorem model_vanishing {Z : Scheme.{0}} (p : Z ⟶ Y.variety.scheme) [IsFinite p]
    {M : ModSh.{0,0,0} Z.𝒪} (hm : M.FP) {j : ℤ} (hj : d ≤ j) : Subsingleton (M.H j) := by
  have := Y.dominant
  let f := Y.morphism ≫ X.scheme.toSpecΓ
  have hd (y) (hy : IsClosed ({f y} : Set (Sp Γ(X.scheme, ⊤)))) : Order.height y < d := by
    have lt : y < genericPoint Y.variety.scheme := by
      refine lt_of_le_not_ge (genericPoint_specializes y) (fun ge ↦ ?_)
      have e := ((show y ⤳ genericPoint Y.variety.scheme from ge).antisymm
        (genericPoint_specializes y)).eq
      have hs : Set.range f ⊆ {f y} := by
        rintro _ ⟨t,rfl⟩
        exact ((genericPoint_specializes t).map f.continuous).mem_closed hy
          (congrArg f e.symm : f (genericPoint Y.variety.scheme) = f y)
      have eq (a : X.scheme) : X.scheme.toSpecΓ a = f y :=
        closure_minimal hs hy (f.denseRange (X.scheme.toSpecΓ a))
      exact hx (X.scheme.toSpecΓ.injective ((eq _).trans (eq _).symm))
    have he := (Order.height_add_one_le lt).trans (height_generic Y dim)
    exact (ENat.add_one_le_iff (Y.variety.structural.height_lt_top y).ne).mp he
  have := relative_vanishing f hd (hm.pushMod p).qc j hj
  exact ((p.map𝒪.isPush_counitMod M).bijective_H_affine hm.qc j).surjective.subsingleton

variable [Smooth Y.variety.structural] (W : ComplexVariety) (hw : W.IsNormal)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

/-- No positivity hypothesis, no twist: this is the divisor sheaf in `PositiveClass`. -/
theorem div_vanishing (D : WeilDivisor W.scheme) {j : ℕ} (hj : d ≤ j) :
    Subsingleton ((divMod W hw D).H j) := by
  have : Smooth W.structural := by rw [hstruct]; infer_instance
  have hv : (divMod W hw D).VB := fun y ↦ (line W hw D (smooth_equation W D) y).vbAt
  exact model_vanishing Y hx dim p hv.fp (by exact_mod_cast hj)

/-- The actual quotient sheaf vanishes in the same range, not one degree later. -/
theorem wall_untwisted (D C : WeilDivisor W.scheme) (h : ∀ E, C E ≤ D E)
    {j : ℕ} (hj : d ≤ j) : Subsingleton ((wall W hw D C h).H j) ∧
    Function.Bijective ((inc W hw D C h).H j) := by
  have van := div_vanishing Y hx dim W hw p hstruct
  have hd := van D hj
  have hc := van C hj
  exact ⟨Cx.zero_of_exact_zero ((exact_wall W hw D C h).les.right (i := (j : ℤ)) rfl) hd
    (van C (j := j+1) (by omega)), Cx.bijective_of_subsingletons _ hc hd⟩

#print axioms model_vanishing
#print axioms div_vanishing
#print axioms wall_untwisted
end Q478.Kodaira60
