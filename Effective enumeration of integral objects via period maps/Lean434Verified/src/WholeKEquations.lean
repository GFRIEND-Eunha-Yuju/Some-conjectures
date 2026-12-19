import PositiveNodeScheme
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-! # Reduced chart equations over the coefficient field -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External

namespace Positive.Whole

private theorem pre_comp_map {R S F : Type} [CommRing R] [CommRing S] [CommRing F]
    (x : Sp F ⟶ Sp R) (f : S →+* R) :
    (Sp.pre x).comp f = Sp.pre (x ≫ Sp.map f) := by
  rw [← Sp.pre_map ((Sp.pre x).comp f), Sp.map_comp, Sp.map_pre]

/-- A field-valued point kills the equations iff it factors through their reduced locus. -/
private theorem factors_radical {R F : Type} [CommRing R] [Field F] (I : Ideal R)
    (x : Sp F ⟶ Sp R) :
    I ≤ RingHom.ker (Sp.pre x) ↔ ∃ z : Sp F ⟶ Sp (R ⧸ I.radical),
      z ≫ Sp.map (Ideal.Quotient.mk I.radical) = x := by
  rw [← (RingHom.ker_isPrime (Sp.pre x)).isRadical.radical_le_iff]
  constructor
  · intro h
    have hz : ∀ a ∈ I.radical, Sp.pre x a = 0 := fun _ ha => RingHom.mem_ker.mp (h ha)
    refine ⟨Sp.map (Ideal.Quotient.lift I.radical (Sp.pre x) hz), ?_⟩
    rw [← Sp.map_comp, Ideal.Quotient.lift_comp_mk, Sp.map_pre]
  · rintro ⟨z, rfl⟩ a ha
    rw [RingHom.mem_ker, ← pre_comp_map, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Cut out the reduced locus over `K` itself. Its points above `jointBase K`
project to precisely the solutions of the coefficient-mapped equations. -/
theorem k_equations {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme}
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) (L : List (MvPolynomial (Fin k) K)) :
    ∃ (Z₀ : Scheme.{0}) (i : Z₀ ⟶ Sp (K ⊗[ℤ] U)),
      IsClosedImmersion i ∧ AlgebraicGeometry.IsReduced Z₀ ∧
      let π := i ≫ Sp.map (Algebra.TensorProduct.includeLeft : K →ₐ[ℤ] K ⊗[ℤ] U).toRingHom
      let α := i ≫ Sp.map (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom ≫ T.u.inv
      ∀ x : Sp qbar ⟶ D.U,
        coordinates T x ∈ points (L.map (MvPolynomial.map (inclQbar K).toRingHom)) ↔
          ∃ t : Sp qbar ⟶ Z₀, t ≫ π = jointBase K ∧ t ≫ α = x := by
  let a := (Algebra.TensorProduct.includeLeft : K →ₐ[ℤ] K ⊗[ℤ] U).toRingHom
  let b := (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom
  let ev := eval₂Hom a (fun j => b (T.l j))
  let I := Ideal.span (ev '' {p | p ∈ L})
  let i : Sp ((K ⊗[ℤ] U) ⧸ I.radical) ⟶ Sp (K ⊗[ℤ] U) := Sp.map (Ideal.Quotient.mk I.radical)
  refine ⟨Sp ((K ⊗[ℤ] U) ⧸ I.radical), i, ?_, ?_, ?_⟩
  · unfold i Sp.map
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  · rw [affine_isReduced_iff]
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  · intro π α x
    -- The two prescribed projections determine a unique point of the tensor spectrum.
    have sq : IsPullback (Sp.map a) (Sp.map b) (Sp.map (algebraMap ℤ K))
        (Sp.map (algebraMap ℤ U)) := Sp.pb_tensor ℤ K U
    let y := sq.lift (jointBase K) (x ≫ T.u.hom) (specZIsTerminal.hom_ext ..)
    have hl : y ≫ Sp.map a = jointBase K := sq.lift_fst ..
    have hr : y ≫ Sp.map b = x ≫ T.u.hom := sq.lift_snd ..
    have ha : (Sp.pre y).comp a = (inclQbar K).toRingHom := by
      rw [pre_comp_map, hl]
      exact Sp.pre_map (inclQbar K).toRingHom
    have hb : (Sp.pre y).comp b = coord T.u x := by
      rw [pre_comp_map, hr, ← show Sp.map (coord T.u x) = x ≫ T.u.hom from coord_spec T.u x,
        Sp.pre_map]
    have hev (p : MvPolynomial (Fin k) K) :
        Sp.pre y (ev p) = aeval (coordinates T x) (MvPolynomial.map (inclQbar K).toRingHom p) := by
      unfold ev
      rw [map_eval₂Hom, ha, aeval_eq_eval, MvPolynomial.eval_map]
      change eval₂ _ (fun j => ((Sp.pre y).comp b) (T.l j)) p = _
      rw [hb]
      rfl
    have hI : coordinates T x ∈ points (L.map (MvPolynomial.map (inclQbar K).toRingHom)) ↔
        I ≤ RingHom.ker (Sp.pre y) := by
      unfold I
      rw [Ideal.span_le]
      constructor
      · rintro hx _ ⟨p, hp, rfl⟩
        exact (hev p).trans (hx _ (List.mem_map_of_mem hp))
      · intro h q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (hev p).symm.trans (h ⟨p, hp, rfl⟩)
    rw [hI, factors_radical]
    apply exists_congr
    intro t
    change t ≫ i = y ↔ t ≫ i ≫ Sp.map a = jointBase K ∧ t ≫ i ≫ Sp.map b ≫ T.u.inv = x
    simp only [← Category.assoc, Iso.comp_inv_eq]
    constructor
    · intro ht
      rw [ht]
      exact ⟨hl, hr⟩
    · rintro ⟨h₁, h₂⟩
      exact sq.hom_ext (h₁.trans hl.symm) (h₂.trans hr.symm)

#print axioms k_equations

end Positive.Whole
