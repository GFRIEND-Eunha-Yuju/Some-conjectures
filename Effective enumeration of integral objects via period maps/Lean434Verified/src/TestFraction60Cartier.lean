import TestFraction60Adjoint
import OAI.NumberTheory.Transcendence.Geo.Proj.General
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open Scheme.IdealSheafData Q478.TheoremSeven.Cone55 Filter Topology
open scoped ENat

variable {V W : ComplexVariety} {D C : WeilDivisor V.scheme} {f : Frames V}
    {s t : V.scheme.Raw} {I J : V.scheme.IdealSheafData} {H : V.scheme.Line}

/-- The effective Cartier zero scheme of a given raw section, including
its exact finite colength at each prime divisor. -/
structure Cut (V : ComplexVariety) (D : WeilDivisor V.scheme) (s : V.scheme.Raw)
    (I : V.scheme.IdealSheafData) : Prop where
  cartier : I.IsCartier
  stalk : ∀ x, I.stalk x = Ideal.span {s x}
  coeff : ∀ E : PrimeDivisor V.scheme, ((I.colength E.1).toNat : ℤ) = D E

lemma Cut.nonneg (h : Cut V D s I) (E : PrimeDivisor V.scheme) : 0 ≤ D E :=
  (h.coeff E) ▸ Int.natCast_nonneg _

lemma Cut.off (h : Cut V D s I) {x : V.scheme} (hu : IsUnit (s x)) : x ∉ I.support := by
  intro hx
  apply I.mem_support_iff_stalk_ne_top.mp hx
  rw [h.stalk,Ideal.span_singleton_eq_top]
  exact hu

theorem Cut.mul (h : Cut V D s I) (k : Cut V C t J) : Cut V (D+C) (s*t) (I*J) := by
  refine ⟨h.cartier.mul k.cartier,fun x ↦ ?_,fun E ↦ ?_⟩
  · rw [stalk_mul,h.stalk,k.stalk,Ideal.span_singleton_mul_span_singleton,Pi.mul_apply]
  · rw [h.cartier.colength_mul,Finsupp.add_apply,← h.coeff E,← k.coeff E,
      ENat.toNat_add (h.cartier.colength_lt_top E.2).ne (k.cartier.colength_lt_top E.2).ne,
      Nat.cast_add]

theorem Cut.cover (h : Cut V D s I) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    Cut W (lift p D) (p.rawMap s) (I.comap p) := by
  refine ⟨h.cartier.comap p,fun x ↦ ?_,fun E ↦ ?_⟩
  · rw [stalk_comap,h.stalk,Ideal.map_span,Set.image_singleton]; rfl
  · rw [etale_colength]
    exact h.coeff (down p E)

lemma Models.constant (h : Models V D f H) (hs : H.Reg s) (x : V.scheme) :
    value f s x = value f s (genericPoint V.scheme) := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp ((h.regular x s).mp (hs x))
  exact (hu (((genericPoint_spec V.scheme).specializes (Set.mem_univ x)).mem_open ho hx)).symm

/-- Read a genuine zero ideal from a line section, not just its divisor class. -/
theorem Models.cut (h : Models V D f H) (hs : H.Reg s) (v : V.scheme.functionFieldˣ)
    (val : ∀ z, value f s z = v.val) :
    ∃ I, Cut V (principalDivisor V.scheme v + D) s I := by
  have e (x : V.scheme) : algebraMap (V.scheme.presheaf.stalk x) V.scheme.functionField (s x) =
      v.val * (f x).val := by
    rw [← val x,value,mul_assoc,inv_mul_cancel₀ (f x).ne_zero,mul_one]
  have ne (x : V.scheme) : s x ≠ 0 := by
    intro hz
    exact mul_ne_zero v.ne_zero (f x).ne_zero ((e x).symm.trans (by rw [hz,map_zero]))
  obtain ⟨I,eq⟩ := exists_ideal_line hs
  refine ⟨I,isCartier_line hs (fun x ↦ mem_nonZeroDivisors_of_ne_zero (ne x)) eq,eq,fun E ↦ ?_⟩
  obtain ⟨_,hx,hf⟩ := h.charts E.1
  have a := ord_local V E.1 E.2 (ne E.1)
  rw [e,V.scheme.ord_mul v.ne_zero (f E.1).ne_zero,hf E hx] at a
  rw [Finsupp.add_apply,principalDivisor_apply,colength,eq]
  exact a.symm

/-- A general section in the given generated system avoids any *finite*
set, including nonclosed generic points. No ampleness/jet hypothesis. -/
theorem Models.avoid (h : Models V D f H) (hg : H.GloballyGenerated) {T : Set V.scheme}
    (ht : T.Finite) :
    ∃ (a : V.scheme.Raw) (v : V.scheme.functionFieldˣ) (I : V.scheme.IdealSheafData), H.Reg a ∧
      (∀ z, value f a z = v.val) ∧ Cut V (principalDivisor V.scheme v + D) a I ∧
      ∀ z ∈ T, IsUnit (a z) ∧ z ∉ I.support := by
  let x := genericPoint V.scheme
  -- `Proj.Normalization` is not in the pinned closure. Use the same OAI
  -- general-coefficient criterion directly on the marked points and η.
  let U := insert x T
  let := (ht.insert x).fintype
  choose t reg atPt using fun z : U ↦ hg z
  have good : ∀ᶠ c in generalCoefficients (↥U) ℂ, ∀ z : U,
      IsUnit ((0 + ∑ i, V.structural.spCoord (c i) * t i) z) :=
    eventually_all.mpr fun z ↦ V.structural.eventually_isUnit_sum 0 ⟨z,atPt z⟩
  obtain ⟨c,hc⟩ := good.exists
  simp only [zero_add] at hc
  let a := ∑ i, V.structural.spCoord (c i) * t i
  have ha : H.Reg a := LineBundle.reg_sum (fun i _ z ↦
    (reg i z).left_mul' (V.structural.regAt_spCoord _ z))
  have avoid (z) (hz : z ∈ U) : IsUnit (a z) := hc ⟨z,hz⟩
  have hu := avoid x (Set.mem_insert _ _)
  have nonzero (z : V.scheme) (hunit : IsUnit (a z)) : value f a z ≠ 0 := mul_ne_zero
    (hunit.map (algebraMap (V.scheme.presheaf.stalk z) V.scheme.functionField)).ne_zero
    (inv_ne_zero (f z).ne_zero)
  have nz := nonzero x hu
  let v := Units.mk0 (value f a x) nz
  have val (z) : value f a z = v.val := h.constant ha z
  obtain ⟨I,hi⟩ := h.cut ha v val
  exact ⟨a,v,I,ha,val,hi,fun z hz ↦
    ⟨avoid z (Set.mem_insert_of_mem _ hz),hi.off (avoid z (Set.mem_insert_of_mem _ hz))⟩⟩

#print axioms Cut.mul
#print axioms Cut.cover
#print axioms Models.cut
#print axioms Models.avoid
end Q478.Fraction60
