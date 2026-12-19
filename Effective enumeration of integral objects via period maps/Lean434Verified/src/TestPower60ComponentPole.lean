import TestPower60ComponentCover
import OAI.AlgebraicGeometry.SectionFields.EffectiveSystems
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! Reduction of the pole argument to integral complex varieties.  The
input class singles out a component downstairs, not a component upstairs.
A nonzero class obtained upstairs extends back by zero over the complement. -/
noncomputable section
namespace Q478.Power60.Component
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 550000

/-- Only the integral finite dominant statement is used. Neither a map over
ℂ nor a flatness or projectivity hypothesis is required in this input. -/
def IntegralPole : Prop :=
  ∀ (X Y : ComplexVariety) (p : Y.scheme ⟶ X.scheme) [IsFinite p] [IsDominant p]
    [Smooth X.structural] [Smooth Y.structural] {ι : Type} [Fintype ι]
    {D : ι → X.scheme.IdealSheafData} {E : ι → Y.scheme.IdealSheafData} {m c : ℕ},
    X.structural.SNC D → Y.structural.SNC E → (∀ i, (D i).comap p = E i ^ m) →
    0 < m → c < m → ∀ (L : X.scheme.Line) (B : Y.scheme.Line) {s : Y.scheme.Raw},
    B.Reg s → (∀ y, ((∏ i, E i) ^ c).stalk y = Ideal.span {s y}) →
    ∀ {q : ℤ}, (∃ a : L.toMod.H q, a ≠ 0) → ∃ b : (B * p.lineMap L).toMod.H q, b ≠ 0

variable {X Y : Scheme.{0}}

/-- Restricting to a clopen subscheme is surjective on actual line cohomology. -/
theorem clopen_H_surjective (C : X.Opens) (hc : IsClosed (C : Set X)) (L : X.Line) (q : ℤ) :
    Function.Surjective ((C.ι.map𝒪.mapLine L).H q) := by
  let U : Bool → X.Opens := fun b => if b then C else ⟨(C : Set X)ᶜ, hc.isOpen_compl⟩
  have part (x : X) : ∃! i, x ∈ U i := by
    by_cases h : x ∈ C
    · refine ⟨true, h, ?_⟩
      intro b hx
      cases b
      · exact (hx h).elim
      · rfl
    · refine ⟨false, h, ?_⟩
      intro b hx
      cases b
      · rfl
      · exact (h hx).elim
  let N (i : Bool) := ((U i).ι.lineMap L).toMod
  have sur := (restriction_bijective U part (M := L.toMod) (N := N)
    (fun i => (U i).ι.map𝒪.mapLine L) (fun i => (U i).ι.map𝒪.isBC_mapLine L) q).surjective
  intro b
  let w := Function.update (fun i => (0 : (N i).H q)) true b
  obtain ⟨a, ha⟩ := sur w
  exact ⟨a, (congrFun ha true).trans (Function.update_self ..)⟩

theorem nonzero_of_clopen (C : X.Opens) (hc : IsClosed (C : Set X)) (L : X.Line) {q : ℤ}
    (h : ∃ b : (C.ι.lineMap L).toMod.H q, b ≠ 0) : ∃ a : L.toMod.H q, a ≠ 0 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, rfl⟩ := clopen_H_surjective C hc L q b
  exact ⟨a, fun h0 => hb (by rw [h0, map_zero])⟩

variable {ι : Type} [Fintype ι] {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData}
    {m c : ℕ} {s : Y.Raw} {q : ℤ}

/-- Restrict all the input data along a commutative square of clopen inclusions.
The upper map need not be the entire pullback. -/
private theorem integral_square (hInt : IntegralPole) (f : X ⟶ Sp ℂ) [QuasiCompact f]
    (p : Y ⟶ X) [IsFinite p] (hD : f.SNC D) (hE : (p ≫ f).SNC E)
    (hRam : ∀ i, (D i).comap p = E i ^ m) (hm : 0 < m) (hc : c < m) (L : X.Line) (B : Y.Line)
    (hs : B.Reg s) (hst : ∀ y, ((∏ i, E i) ^ c).stalk y = Ideal.span {s y})
    {C T : Scheme.{0}} [IsIntegral C] [IsIntegral T] (i : C ⟶ X) (j : T ⟶ Y)
    [IsOpenImmersion i] [IsClosedImmersion i] [IsOpenImmersion j] [IsClosedImmersion j]
    (r : T ⟶ C) [IsFinite r] [IsDominant r] (w : r ≫ i = j ≫ p)
    (hne : ∃ a : (i.lineMap L).toMod.H q, a ≠ 0) :
    ∃ b : (j.lineMap (B * p.lineMap L)).toMod.H q, b ≠ 0 := by
  have hd := hD.precomp i
  have he := hE.precomp j
  have := hd.smooth
  have := he.smooth
  let V : ComplexVariety := ⟨C, i ≫ f, inferInstance, inferInstance, inferInstance⟩
  let W : ComplexVariety := ⟨T, j ≫ p ≫ f, inferInstance, inferInstance, inferInstance⟩
  have ram (k : ι) : ((D k).comap i).comap r = (E k).comap j ^ m := by
    rw [← comap_comp, w, comap_comp, hRam, comap_pow]
  have st (t : T) : ((∏ k, (E k).comap j) ^ c).stalk t = Ideal.span {j.rawMap s t} := by
    rw [← comap_prod, ← comap_pow, stalk_comap, hst, Ideal.map_span, Set.image_singleton]
    rfl
  have line : r.lineMap (i.lineMap L) = j.lineMap (p.lineMap L) := by
    simpa only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] using
      congrArg (fun a : T ⟶ X => a.lineMap L) w
  rw [map_mul, ← line]
  exact hInt V W r hd he ram hm hc (i.lineMap L) (j.lineMap B) (hs.pull j) st hne

/-- The original source and target need not be integral. The intermediate
finite flat cover is restricted to the detected component, and then to a
single component of its inverse image. -/
theorem pole_of_integral (hInt : IntegralPole) (f : X ⟶ Sp ℂ) [IsProjective f]
    (p : Y ⟶ X) [IsFinite p] [Flat p] [Surjective p] (hD : f.SNC D) (hE : (p ≫ f).SNC E)
    (hRam : ∀ i, (D i).comap p = E i ^ m) (hm : 0 < m) (hc : c < m) (L : X.Line) (B : Y.Line)
    (hs : B.Reg s) (hst : ∀ y, ((∏ i, E i) ^ c).stalk y = Ideal.span {s y})
    (hne : ∃ a : L.toMod.H q, a ≠ 0) : ∃ b : (B * p.lineMap L).toMod.H q, b ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  have := hD.smooth
  have := hE.smooth
  have := IsProjective.isProper f
  obtain ⟨C, _, cl, ci, hC, hn⟩ := exists_restriction f (L := L) ha
  let U := p ⁻¹ᵁ C
  have cu : IsClosed (U : Set Y) := cl.isClosed.preimage p.continuous
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by rw [U.range_ι]; exact cu)
  have : Surjective (p ∣_ C) := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict p C).flip inferInstance
  have : Smooth ((p ∣_ C) ≫ C.ι ≫ f) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    infer_instance
  obtain ⟨T, _, ct, ti, hT, fin, _, sur, _⟩ := exists_component_cover (C.ι ≫ f) (p ∣_ C)
  apply nonzero_of_clopen U cu
  apply nonzero_of_clopen T ct.isClosed
  have w : (T.ι ≫ (p ∣_ C)) ≫ C.ι = (T.ι ≫ U.ι) ≫ p := by
    rw [Category.assoc, morphismRestrict_ι, Category.assoc]
  have hn' := integral_square hInt f p hD hE hRam hm hc L B hs hst C.ι (T.ι ≫ U.ι)
    (T.ι ≫ (p ∣_ C)) w (q := q) ⟨_, hn⟩
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at hn'
  exact hn'

#check IntegralPole
#check pole_of_integral
#print axioms clopen_H_surjective
#print axioms nonzero_of_clopen
#print axioms pole_of_integral
end Q478.Power60.Component
