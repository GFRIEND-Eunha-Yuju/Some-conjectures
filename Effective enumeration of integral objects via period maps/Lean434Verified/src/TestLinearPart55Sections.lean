import TestLinearPart55Base

/-! Comparison inside the function fields used by `Volume.h0`. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.LinearPart55
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
  (π : X ⟶ Sp K) (L : X.Line) (t : Z ⟶ X) [IsDominant t]

/-- Pullback on generic values, divided by the *one fixed* Cartier equation.
    The inclusion in the new section space is proved using all regular sections. -/
theorem sections_embedding (hc : ((baseIdeal L).comap t).IsCartier) :
    letI := π.spFn.toAlgebra
    letI := (t ≫ π).spFn.toAlgebra
    ∃ f : Volume.sections π L →ₗ[K]
        Volume.sections (t ≫ π) (t.lineMap L / cartierLine ((baseIdeal L).comap t)),
      Function.Injective f ∧ ∀ v, Z.atGen (cartierSection ((baseIdeal L).comap t)) *
        (f v).val = t.mapFn v.val := by
  let := π.spFn.toAlgebra
  let := (t ≫ π).spFn.toAlgebra
  let I := (baseIdeal L).comap t
  let M := t.lineMap L / cartierLine I
  let d := Z.atGen (cartierSection I)
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero ((cuts_cartier hc).regular hc (genericPoint Z))
  let u : X.Fn →ₐ[K] Z.Fn := { t.mapFn with commutes' := fun c ↦ (t.spFn_comp π c).symm }
  let g : X.Fn →ₗ[K] Z.Fn := d⁻¹ • u.toLinearMap
  have eg (x : X.Fn) : d * g x = t.mapFn x := by
    change d * (d⁻¹ * t.mapFn x) = _
    rw [mul_inv_cancel_left₀ hd]
  obtain ⟨q, hq, eq⟩ := divide_system L t hc
  have mem (v : Volume.sections π L) : g v.val ∈ Volume.sections (t ≫ π) M := by
    obtain ⟨a, s, hs, rfl⟩ := v
    let i : System L := ⟨s, hs⟩
    refine ⟨q i, hq.reg i, mul_left_cancel₀ hd ?_⟩
    change Z.atGen (cartierSection I) * Z.atGen (q i) = d * g (X.atGen s)
    rw [eg, ← map_mul, eq, t.atGen_rawMap]
  let f := (g.comp (Volume.sections π L).subtype).codRestrict (Volume.sections (t ≫ π) M) mem
  refine ⟨f, ?_, fun v ↦ eg v.val⟩
  intro v w h
  apply Subtype.ext
  apply t.mapFn.injective
  rw [← eg, ← eg]
  exact congrArg (fun b : Volume.sections (t ≫ π) M ↦ d * b.val) h

/-- Finiteness is needed only upstairs. No dimension estimate from the cardinality
    of a generating family is used. -/
theorem h0_moving [CharZero K] [IsProper (t ≫ π)] (hc : ((baseIdeal L).comap t).IsCartier) :
    Volume.h0 π L ≤ Volume.h0 (t ≫ π) (t.lineMap L / cartierLine ((baseIdeal L).comap t)) := by
  let := π.spFn.toAlgebra
  let := (t ≫ π).spFn.toAlgebra
  have := Volume.finite_sections (t ≫ π) (t.lineMap L / cartierLine ((baseIdeal L).comap t))
  obtain ⟨f, hf, _⟩ := sections_embedding π L t hc
  exact LinearMap.finrank_le_finrank_of_injective hf

end Positive.Active.Deng.LinearPart55
end
