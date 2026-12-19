import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant

/-! # Bigness via generically independent logarithmic differentials

The coefficient lines of the differentials can vary. Their tensor product
maps to the determinant by exterior multiplication. Independence over one
local ring suffices, even when the determinant vanishes in its residue field.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.LogDifferential
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {M E : ModSh.{0, 0, 0} X.𝒪} {n : ℕ}

/-- The top wedge of twisted forms is regular in the product twist. Local
frames for the individual lines need not be compatible with one another. -/
theorem regAt_twisted_volume (h : M.VBOfRank n) {x : X}
    {K : Fin n → X.Line} {v : Fin n → M.Raw} (hv : ∀ i, M.TwRegAt (K i) x (v i)) :
    ((∏ i, K i) * M.detLine).RegAt x (fun y => h.volume y (fun i => v i y)) := by
  choose u hu using fun i => (K i).exists_frame' x
  have hf : (∏ i, K i).RegAt x (∏ i, u i).val := by
    rw [Units.coe_prod]
    exact LineBundle.regAt_prod (fun i _ => hu i)
  rw [hf.line_mul_iff, ← Finset.prod_inv_distrib, Units.coe_prod]
  have hr := h.regAt_volume (x := x) (t := fun i => ((u i)⁻¹).val • v i)
    (fun i => (hu i).tw_iff.mp (hv i))
  refine (congrArg (M.detLine.RegAt x) ?_).mp hr
  funext y
  rw [Pi.mul_apply, Finset.prod_apply]
  exact (h.volume y).map_smul_univ (fun i => ((u i)⁻¹).val y) (fun i => v i y)

/-- In local frames the wedge acquires exactly the product of the frame factors. -/
theorem reg_wedge (h : M.VBOfRank n) {L : Fin n → X.Line}
    (ω : ∀ i, (L i).toMod.Hom M) :
    (M.detLine / ∏ i, L i).Reg
      (fun y => h.volume y (fun i => ModSh.lineCoeff (ω i) y)) := by
  rw [div_eq_mul_inv, mul_comm, ← Finset.prod_inv_distrib]
  exact fun x => regAt_twisted_volume h (fun i => ModSh.twRegOn_lineCoeff (ω i) (Set.mem_univ x))

/-- The actual top exterior power of a line twist, with its stalk map given by
exactly the determinant identification of the untwisted bundle. -/
def twistedDetEquiv (h : M.VBOfRank n) (T : X.Line) :
    ((M.twist T).exterior n).Equiv (T ^ n * M.detLine).toMod where
  stalk x := h.detLinearEquiv x
  good := (((M.twist T).generates_wedge n).equiv_iff (T ^ n * M.detLine).toMod
    (fun x => h.detLinearEquiv x)).mpr (by
      refine Sheets.map_of_regAt fun x v hv => ?_
      have hr := regAt_twisted_volume h (x := x) (K := fun _ => T)
        (v := fun i y => v y i) (ModSh.regAt_pi_iff.mp hv)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hr
      exact hr)

variable [IsIntegral X]

/-- A rank test on a single stalk suffices. No choice of a frame on a dense open
or assumption of a nonvanishing fibre determinant is needed. -/
theorem volume_ne_zero (h : M.VBOfRank n) {x : X} {v : Fin n → M x}
    (hi : LinearIndependent (X.Os x) v) : h.volume x v ≠ 0 := by
  obtain ⟨b⟩ := h.exists_os_basis x
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  let f := b.constr (X.Os x) v
  have hinj : Function.Injective f := b.injective_constr_of_linearIndependent hi
  have hd : LinearMap.det f ≠ 0 := fun hz =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hinj)
  rw [h.volume_basis b]
  apply mul_ne_zero (h.isUnit_volume_basis b).ne_zero
  have he : f ∘ b = v := funext fun i => b.constr_basis _ _ i
  rw [← he, b.det_comp, b.det_self, mul_one]
  exact hd

/-- Nonzero global line maps are detected at the generic point. -/
theorem eff_of_hom {A B : X.Line} (f : A.toMod.Hom B.toMod) (hf : f ≠ 0) :
    Eff (B / A) := by
  have hr : (B / A).Reg (ModSh.lineCoeff f) := by
    rw [div_eq_mul_inv, mul_comm]
    exact fun x => ModSh.twRegOn_lineCoeff f (Set.mem_univ x)
  refine eff_iff_atGen.mpr ⟨_, hr, fun hz => hf ?_⟩
  have he := hr.eq_of_atGen_eq (B / A).reg_zero (hz.trans (map_zero X.atGen).symm)
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro a
  rw [← ModSh.lineCoeff_apply, he]
  exact smul_zero _

/-- Effectivity of the determinant divided by the product of the source lines. -/
theorem eff_det_of_forms (h : M.VBOfRank n) {L : Fin n → X.Line}
    (ω : ∀ i, (L i).toMod.Hom M) {x : X}
    (hi : LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x)) :
    Eff (M.detLine / ∏ i, L i) := by
  have hr := reg_wedge h ω
  refine eff_iff_atGen.mpr ⟨_, hr, fun hz => volume_ne_zero h hi ?_⟩
  exact (hr x).eq_apply ((M.detLine / ∏ i, L i).reg_zero x) (hz.trans (map_zero X.atGen).symm)

/-- Exterior multiplication for a bundle map. The source need not split as a sum
of lines. Its determinant maps nontrivially as soon as one stalk map is injective. -/
theorem eff_det_of_injective (hE : E.VBOfRank n) (hM : M.VBOfRank n)
    {T : X.Line} (u : E.Hom (M.twist T)) {x : X} (hi : Function.Injective (u x)) :
    Eff ((T ^ n * M.detLine) / E.detLine) := by
  let f := (twistedDetEquiv hM T).toHom.comp ((u.exterior n).comp hE.detEquiv.symm.toHom)
  apply eff_of_hom f
  intro hf
  obtain ⟨b⟩ := hE.exists_os_basis x
  have hu : LinearIndependent (X.Os x) (u x ∘ b) :=
    b.linearIndependent.map' (u x) (LinearMap.ker_eq_bot.mpr hi)
  apply volume_ne_zero hM (x := x) (v := u x ∘ b) hu
  have he : f x (hE.volume x b) = 0 := by rw [hf]; rfl
  change hM.detLinearEquiv x (u.exterior n x
    ((hE.detLinearEquiv x).symm (hE.detLinearEquiv x (Wedge.wedge _ n b)))) = 0 at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact (congrArg (hM.detLinearEquiv x) (u.exterior_wedge x b).symm).trans he

theorem big_of_power_map {H B : X.Line} (hH : Big H) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (φ : (H ^ a).toMod.Hom (B ^ b).toMod) (hφ : φ ≠ 0) :
    Big B := by
  apply (big_pow_iff hb).mp
  simpa only [mul_div_cancel] using (hH.pow ha).mul_eff (eff_of_hom φ hφ)

variable {k : Type} [Field k] {π : X ⟶ Sp k} {D : Set X}

/-- The coefficient bundles may be different. Only their product has to be big. -/
theorem big_logCanonical_of_forms (h : SNCN π D n) {L : Fin n → X.Line}
    (ω : ∀ i, (L i).toMod.Hom (logCotangent π D)) {x : X}
    (hi : LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x))
    (hL : Big (∏ i, L i)) : Big (logCanonical π D) := by
  apply h.logCanonical_iso.big_iff.mpr
  simpa only [mul_div_cancel] using hL.mul_eff (eff_det_of_forms h.logCot ω hi)

/-- Transfer positivity from a big Hodge line through a full-rank system
of logarithmic differentials with arbitrary coefficient lines. -/
theorem big_logCanonical_of_hodge_forms (h : SNCN π D n) {H : X.Line} (hH : Big H)
    {L : Fin n → X.Line} (ω : ∀ i, (L i).toMod.Hom (logCotangent π D)) {x : X}
    (hi : LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : (H ^ a).toMod.Hom ((∏ i, L i) ^ b).toMod) (hφ : φ ≠ 0) :
    Big (logCanonical π D) :=
  big_logCanonical_of_forms h ω hi (big_of_power_map hH ha hb φ hφ)

/-- A full-rank map to the twisted logarithmic cotangent bundle costs exactly
`n` copies of the coefficient line in the determinant comparison. -/
theorem big_logCanonical_of_twisted_injective (h : SNCN π D n) (hE : E.VBOfRank n)
    {T : X.Line} (u : E.Hom ((logCotangent π D).twist T)) {x : X}
    (hi : Function.Injective (u x)) (hdet : Big (E.detLine / T ^ n)) :
    Big (logCanonical π D) := by
  apply h.logCanonical_iso.big_iff.mpr
  have hb := hdet.mul_eff (eff_det_of_injective hE h.logCot u hi)
  rw [mul_comm, div_mul_div_cancel, mul_comm, mul_div_cancel_right] at hb
  exact hb

/-- Untwisted case, in particular for a subbundle of full generic rank. -/
theorem big_logCanonical_of_injective (h : SNCN π D n) (hE : E.VBOfRank n)
    (u : E.Hom (logCotangent π D)) {x : X} (hi : Function.Injective (u x))
    (hdet : Big E.detLine) : Big (logCanonical π D) := by
  let u' : E.Hom ((logCotangent π D).twist 1) :=
    ⟨u.stalk, Sheets.map_of_regAt fun _ _ hv => ModSh.twist_one_regAt.mpr (u.regAt hv)⟩
  exact big_logCanonical_of_twisted_injective h hE u' (x := x) hi (by simpa using hdet)

/-- A Hodge line contributing a positive power to the normalized determinant
of a bundle of logarithmic differentials implies log general type. -/
theorem big_logCanonical_of_hodge_injective (h : SNCN π D n) (hE : E.VBOfRank n)
    {H T : X.Line} (hH : Big H) (u : E.Hom ((logCotangent π D).twist T))
    {x : X} (hi : Function.Injective (u x)) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : (H ^ a).toMod.Hom ((E.detLine / T ^ n) ^ b).toMod) (hφ : φ ≠ 0) :
    Big (logCanonical π D) :=
  big_logCanonical_of_twisted_injective h hE u hi (big_of_power_map hH ha hb φ hφ)

/-- A presentation by powers of the big line computes the positivity needed
above, with no line-map hypothesis. For a resolution `0 → ⊕ H^a → ⊕ H^b → E → 0`
and a generically injective `E → Ω¹(log D) ⊗ H^t`, the net weight is
`∑ b - ∑ a - t * n`. The weights and the twist may be negative. -/
theorem big_logCanonical_of_hodge_presentation (h : SNCN π D n) (hE : E.VBOfRank n)
    {H : X.Line} (hH : Big H) {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℤ) (b : κ → ℤ)
    (i : (ModSh.pi fun j => (H ^ a j).toMod).Hom (ModSh.pi fun j => (H ^ b j).toMod))
    (p : (ModSh.pi fun j => (H ^ b j).toMod).Hom E)
    (hi : ∀ y, Function.Injective (i y)) (hex : ∀ y, Function.Exact (i y) (p y))
    (hp : ∀ y, Function.Surjective (p y)) (hr : Fintype.card ι + n = Fintype.card κ)
    {t : ℤ} (u : E.Hom ((logCotangent π D).twist (H ^ t)))
    {x : X} (hu : Function.Injective (u x))
    (hw : t * (n : ℤ) < (∑ j, b j) - ∑ j, a j) : Big (logCanonical π D) := by
  apply big_logCanonical_of_twisted_injective h hE u hu
  obtain ⟨e⟩ := ModSh.det_quotient_powers (L := H) (u := a) (v := b)
    i p hi hex hp hE.exists_basis hr rfl
  let s := (∑ j, b j) - ∑ j, a j
  have he : E.detLine.Isomorphic (H ^ s) :=
    LineBundle.isomorphic_iff_equiv.mpr ⟨hE.detEquiv.symm.trans e⟩
  rw [div_eq_mul_inv, (he.mul (.refl _)).big_iff,
    ← zpow_natCast (H ^ t) n, ← zpow_mul, ← zpow_sub]
  have hpos : 0 < s - t * (n : ℤ) := sub_pos.mpr hw
  have hnat : 0 < (s - t * (n : ℤ)).toNat := by omega
  have hb := hH.pow hnat
  rwa [← zpow_natCast, Int.toNat_of_nonneg hpos.le] at hb

#print axioms regAt_twisted_volume
#print axioms reg_wedge
#print axioms twistedDetEquiv
#print axioms volume_ne_zero
#print axioms eff_of_hom
#print axioms eff_det_of_forms
#print axioms eff_det_of_injective
#print axioms big_of_power_map
#print axioms big_logCanonical_of_forms
#print axioms big_logCanonical_of_hodge_forms
#print axioms big_logCanonical_of_twisted_injective
#print axioms big_logCanonical_of_injective
#print axioms big_logCanonical_of_hodge_injective
#print axioms big_logCanonical_of_hodge_presentation

end
end Positive.LogDifferential
