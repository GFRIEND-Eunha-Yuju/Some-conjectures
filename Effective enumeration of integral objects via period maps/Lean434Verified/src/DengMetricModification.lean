import DengSmoothMetric
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

/-! # Curvature on a modification, positivity on the original variety

For a proper birational map `f : Y ⟶ X` we descend actual sections of pulled-back
lines by Hartogs. In particular the big perturbations in `Approximable` can be
pulled up and their effective powers descended. Only the corrected line upstairs
needs a metric. The correction is **subtracted** upstairs and multiplied back
before descent; it need not be exceptional, and it need not descend itself.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
open Higgs
namespace SmoothMetric

private theorem eq_of_pull {U V : Scheme.{0}} [IsIntegral U] [IsIntegral V]
    (i : U ⟶ V) [IsDominant i] {L : V.Line} {a b : V.Raw}
    (ha : L.Reg a) (hb : L.Reg b) (e : i.rawMap a = i.rawMap b) : a = b := by
  apply ha.eq_of_atGen_eq hb
  apply i.mapFn.injective
  rw [← i.atGen_rawMap, ← i.atGen_rawMap, e]

section Descent
variable {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsIntegral X.X]
    {Y : Scheme.{0}} [IsIntegral Y] {f : Y ⟶ X.X} [IsProper f] {L : X.X.Line}

/-- The actual section extends uniquely, not just some section of some power.
The isomorphism locus contains every DVR point; generic equality then gives
agreement on all of `Y`, including the exceptional locus. -/
theorem descend_section (hf : Birat f) {t : Y.Raw} (ht : (f.lineMap L).Reg t) :
    ∃! a : X.X.Raw, L.Reg a ∧ f.rawMap a = t := by
  let U := f ⁻¹ᵁ isoLocus f
  have hdvr : ∀ x : X.X, IsDiscreteValuationRing (X.X.presheaf.stalk x) →
      x ∈ Set.range (f ∣_ isoLocus f ≫ (isoLocus f).ι) := by
    intro x hx
    obtain ⟨y,hy⟩ := (f ∣_ isoLocus f).surjective ⟨x,hf.mem_isoLocus_of_valuationRing x⟩
    exact ⟨y, congrArg (isoLocus f).ι hy⟩
  have hr : ((f ∣_ isoLocus f ≫ (isoLocus f).ι).lineMap L).Reg (U.ι.rawMap t) := by
    rw [morphismRestrict_ι, Scheme.Hom.comp_lineMap]
    exact ht.pull U.ι
  obtain ⟨a,ha,e⟩ := extends_of_dvr (normal_of_smooth X.π) hdvr hr
  rw [morphismRestrict_ι, Scheme.Hom.comp_rawMap, RingHom.comp_apply] at e
  have : IsDominant U.ι := Opens.isDominant_ι hf.dense_preimage_isoLocus
  have : Nonempty U := U.ι.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion U.ι
  have he := eq_of_pull U.ι (ha.pull f) ht e
  have := hf.isDominant
  exact ⟨a, ⟨ha,he⟩, fun b hb => eq_of_pull f hb.1 ha (hb.2.trans he.symm)⟩

theorem eff_pull_iff (hf : Birat f) : Eff (f.lineMap L) ↔ Eff L := by
  have := hf.isDominant
  refine ⟨?_, fun h => h.pull f⟩
  rintro ⟨t,ht,y,hy⟩
  obtain ⟨a,⟨ha,rfl⟩,_⟩ := descend_section X hf ht
  exact ⟨a,ha,f y,(f.isUnit_rawMap a y).mp hy⟩

theorem qEff_pull_iff (hf : Birat f) : QEff (f.lineMap L) ↔ QEff L := by
  have := hf.isDominant
  refine ⟨?_, fun h => h.pull f⟩
  rintro ⟨n,hn,h⟩
  exact ⟨n,hn,(eff_pull_iff X hf).mp (by rwa [map_pow])⟩

/-- Pull up a big test line and descend the *same* exponent and effective power. -/
theorem approximable_of_pull (hf : Birat f) (h : Approximable (f.lineMap L)) :
    Approximable L := by
  intro A hA s
  obtain ⟨t,ht,hq⟩ := h _ (hA.pull_birat hf) s
  refine ⟨t,ht,(qEff_pull_iff X hf).mp ?_⟩
  rwa [map_mul, map_pow, map_pow]

variable [IsProjective X.π]

/-- The big test line used for the converse comes from projectivity of `X`. -/
theorem big_pull_iff (hf : Birat f) : Big (f.lineMap L) ↔ Big L := by
  refine ⟨fun h => ?_, fun h => h.pull_birat hf⟩
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple X.π
  obtain ⟨n,hn,he⟩ := h.exists_eff_div (f.lineMap A)
  refine (big_iff_exists_eff_div hA.big).mpr ⟨n,hn,(eff_pull_iff X hf).mp ?_⟩
  rwa [map_div, map_pow]

/-- For the reverse direction the upstairs perturbation need not be pulled back. -/
theorem approximable_pull_iff (hf : Birat f) : Approximable (f.lineMap L) ↔ Approximable L := by
  refine ⟨approximable_of_pull X hf, fun h B hB s => ?_⟩
  have := hf.isDominant
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple X.π
  obtain ⟨n,hn,he⟩ := hB.exists_eff_div (f.lineMap A)
  obtain ⟨t,ht,hq⟩ := h A hA.big (s*n)
  have g := he.qEff.mul (hq.pull f)
  rw [map_mul, map_pow, map_pow, ← mul_assoc, div_mul_cancel] at g
  refine ⟨t,ht,QEff.of_pow ?_ hn⟩
  rwa [mul_pow, pow_right_comm (f.lineMap L ^ s) t n, ← pow_mul (f.lineMap L) s n]
end Descent

/-- The canonical section of `O(E)` works for any effective Cartier divisor,
including nonreduced ones. -/
theorem eff_cartier {Y : Scheme.{0}} [IsIntegral Y] {E : Y.IdealSheafData}
    (hE : E.IsCartier) : Eff (cartierLine E) := by
  have h := cuts_cartier hE
  have hne : Y.atGen (cartierSection E) ≠ 0 :=
    nonZeroDivisors.ne_zero (h.regular hE (genericPoint Y))
  refine ⟨_,h.reg,genericPoint Y,?_⟩
  change IsUnit (Y.atGen (cartierSection E))
  exact isUnit_iff_ne_zero.mpr hne

section Metric
variable {k : Type} [Field k] (X Y : SchFT k) [Smooth X.π] [IsIntegral X.X]
    [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X] (s : (Sp k).pt ℂ)
    {f : Y.X ⟶ X.X} [IsProper f] {L : X.X.Line} {ω : KForm (Y.pt s)}

/-- A metric on `M` suffices if a positive power of the pullback differs from
`M` by a rationally effective line. The denominator need not be one. -/
theorem approximable_of_modified_power (hf : Birat f) {m : ℕ} (hm : 0 < m) {M : Y.X.Line}
    (he : QEff ((f.lineMap L) ^ m / M)) (hw : Weak (Y.holLine s M) ω) :
    Approximable L := by
  have hp := approx_mul (approximable_of_qEff he) (approximable_of_weak Y s hw)
  rw [div_mul_cancel, ← map_pow] at hp
  have h := approximable_of_pull X hf hp
  intro A hA n
  obtain ⟨t,ht,hq⟩ := h A hA n
  rw [pow_right_comm L m n, ← pow_mul] at hq
  exact ⟨m*t,lt_of_lt_of_le ht (Nat.le_mul_of_pos_left t hm),hq⟩

/-- Only `f*L ⊗ O(-E)` carries the weak metric. No metric on `X` is used. -/
theorem approximable_of_modification (hf : Birat f) {E : Y.X.Line} (he : Eff E)
    (hw : Weak (Y.holLine s (f.lineMap L / E)) ω) : Approximable L := by
  apply approximable_of_pull X hf
  have h := (approximable_of_weak Y s hw).mul_eff he
  rwa [div_mul_cancel] at h

/-- For a map of varieties over the field, projectivity upstairs supplies
properness. The effective Cartier ideal supplies the section, not a hypothesis. -/
theorem approximable_of_cartier_modification (g : Y ⟶ X) (hg : Birat g.hom)
    {E : Y.X.IdealSheafData} (hE : E.IsCartier)
    (hw : Weak (Y.holLine s (g.hom.lineMap L / cartierLine E)) ω) : Approximable L := by
  have : IsProper (g.hom ≫ X.π) := by rw [g.over]; exact IsProjective.isProper Y.π
  have := IsProper.of_comp g.hom X.π
  exact approximable_of_modification X Y s hg (eff_cartier hE) hw

/-- The exterior target is `L`, hence the modification must be applied to its
**inverse**. Neither the exterior map nor its source is pulled upstairs. -/
theorem bound_of_modified_weak_dual (hf : Birat f) {E : Y.X.Line} (he : Eff E)
    {K : ModSh.{0,0,0} X.X.𝒪} {r : ℕ} (v : (K.exterior r).Hom L.toMod) (hv : v ≠ 0)
    (hw : Weak (Y.holLine s (f.lineMap (L⁻¹) / E)) ω) : KernelBound K r :=
  KernelBound.of_exterior_map v hv (approximable_of_modification X Y s hf he hw)
end Metric

/-- Even the modification may vary with the approximation. Only the twist `B`
is fixed; no metric on an unperturbed pullback is required. For a test slope
`r`, take `n` large enough that `A^n / B^(2r)` is big, then cancel `B^(2r)`. -/
theorem approximable_of_cofinal_modifications {k : Type} [Field k] (X : SchFT k)
    [Smooth X.π] [IsIntegral X.X] (s : (Sp k).pt ℂ) (B : X.X.Line) {L : X.X.Line}
    (h : ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ (Y : SchFT k) (_ : IsIntegral Y.X) (_ : IsProjective Y.π) (_ : Smooth Y.π)
        (g : Y ⟶ X), Birat g.hom ∧ ∃ E : Y.X.IdealSheafData, E.IsCartier ∧
          ∃ ω : KForm (Y.pt s), Weak (Y.holLine s (g.hom.lineMap (B * L ^ n) / cartierLine E)) ω) :
    Approximable L := by
  intro A hA r
  obtain ⟨b,_,he⟩ := hA.exists_eff_div (B ^ (r*2))
  obtain ⟨n,hn,Y,_,_,_,g,hg,E,hE,ω,hw⟩ := h b
  have hp := approximable_of_cartier_modification X Y s g hg hE hw
  have ha : Big (A ^ n / B ^ (r*2)) := by
    have ha' := (hA.pow (Nat.sub_pos_of_lt hn)).mul_eff he
    rwa [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hn.le] at ha'
  have hb := hp.big_mul_pow ha (r*2)
  rw [mul_pow, ← mul_assoc, div_mul_cancel] at hb
  refine ⟨2,by decide,QEff.of_pow ?_ (Nat.zero_lt_of_lt hn)⟩
  rw [mul_pow, ← pow_mul L r 2, pow_right_comm L (r*2) n]
  exact hb.qEff
end SmoothMetric

/-- Application to the actual contraction image on `X`. The only curvature
input is on the corrected pullback of the dual determinant target on `Y`. -/
theorem big_of_slice_modified_weak_dual (X Y : SchFT ℂ)
    [Smooth X.π] [IsProjective X.π] [IsIntegral X.X]
    [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (g : Y ⟶ X) (hg : Birat g.hom) {E : Y.X.IdealSheafData} (hE : E.IsCartier)
    {H L : X.X.Line} {K : ModSh.{0,0,0} X.X.𝒪} {k : ℕ}
    (hM : (power (cotangent X.π) k).VB)
    (u : H.toMod.Hom (K.tensor (power (cotangent X.π) k)))
    (hH : Big H) {a : H.toMod (genericPoint X.X)} (ha : u (genericPoint X.X) a ≠ 0)
    (v : ((sliceSheaf hM u).exterior (sliceRank hM u)).Hom L.toMod) (hv : v ≠ 0)
    {ω : KForm (Y.pt cxPt)}
    (hw : SmoothMetric.Weak (Y.holLine cxPt (g.hom.lineMap (L⁻¹) / cartierLine E)) ω) :
    Big (canonical X.π) :=
  big_of_slice_bound hM u hH ha (KernelBound.of_exterior_map v hv
    (SmoothMetric.approximable_of_cartier_modification X Y cxPt g hg hE hw))

#print axioms SmoothMetric.descend_section
#print axioms SmoothMetric.eff_pull_iff
#print axioms SmoothMetric.qEff_pull_iff
#print axioms SmoothMetric.big_pull_iff
#print axioms SmoothMetric.approximable_of_pull
#print axioms SmoothMetric.approximable_pull_iff
#print axioms SmoothMetric.eff_cartier
#print axioms SmoothMetric.approximable_of_modified_power
#print axioms SmoothMetric.approximable_of_modification
#print axioms SmoothMetric.approximable_of_cartier_modification
#print axioms SmoothMetric.bound_of_modified_weak_dual
#print axioms SmoothMetric.approximable_of_cofinal_modifications
#print axioms big_of_slice_modified_weak_dual
end Positive.Active.Deng
end
