import ActiveBoundary
import LogDifferential

/-! # Positivity on the selected boundary

We use an algebraic approximation property for the normalized determinant.
The condition is stated entirely in terms of line bundles and sections.
No comparison between analytic curvature and this condition is assumed as a theorem.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Filter
namespace Positive.Active
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {H A B : X.Line} {s l : ℕ}

/-- Arbitrarily small big perturbations have a section in some positive power.
The two quantifiers make our precise notion of approximation explicit. -/
def Approximable (H : X.Line) : Prop :=
  ∀ A : X.Line, Big A → ∀ s : ℕ, ∃ t : ℕ, 1 < t ∧ QEff (A * (H ^ s) ^ t)

variable [IsIntegral X]

theorem approximable_of_qEff (h : QEff H) : Approximable H :=
  fun _ ha s => ⟨2, by decide, ha.qEff.mul ((h.pow s).pow _)⟩

theorem Approximable.mul_eff (h : Approximable H) (hb : Eff B) : Approximable (H * B) := by
  intro A ha s
  obtain ⟨t,ht,hq⟩ := h A ha s
  refine ⟨t,ht,?_⟩
  rw [mul_pow, mul_pow, ← mul_assoc]
  exact hq.mul ((hb.pow s).pow t).qEff

theorem Approximable.big_mul_pow (h : Approximable H) (ha : Big A) (s : ℕ) :
    Big (A * H ^ s) := by
  obtain ⟨t,ht,hq⟩ := h A ha s
  apply (big_pow_iff (show 0 < t by omega)).mp
  have ha' := (ha.pow (show 0 < t - 1 by omega)).mul_qEff hq
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel ht.le, ← mul_pow] at ha'
  exact ha'

variable {k : Type} [Field k] {π : X ⟶ Sp k} {D : Set X}

/-- A sufficient condition phrased in independent logarithmic differentials.
The normalized product of their coefficients is allowed to be approximable. -/
def Forms (π : X ⟶ Sp k) (D : Set X) (H : X.Line) (l : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : ∀ x, π.rdim x = n) (C : Fin n → X.Line)
    (ω : ∀ i, (C i).toMod.Hom (logCotangent π D)) (x : X),
      LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x) ∧
      Approximable ((∏ i, C i) ^ l / H)

omit [IsIntegral X] in
theorem Forms.of_hom {n : ℕ} (hd : ∀ x, π.rdim x = n) (C : Fin n → X.Line)
    (ω : ∀ i, (C i).toMod.Hom (logCotangent π D)) (x : X)
    (hi : LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x))
    (h : Approximable ((∏ i, C i) ^ l / H)) : Forms π D H l := ⟨n,hd,C,ω,x,hi,h⟩

theorem Forms.of_section {n : ℕ} (hd : ∀ x, π.rdim x = n) (C : Fin n → X.Line)
    (ω : ∀ i, (C i).toMod.Hom (logCotangent π D)) (x : X)
    (hi : LinearIndependent (X.Os x) (fun i => ModSh.lineCoeff (ω i) x))
    {b : ℕ} (hb : 0 < b)
    (φ : (H ^ b).toMod.Hom (((∏ i, C i) ^ l) ^ b).toMod) (hne : φ ≠ 0) : Forms π D H l := by
  apply Forms.of_hom hd C ω x hi
  apply approximable_of_qEff
  exact ⟨b,hb,by rw [div_pow]; exact LogDifferential.eff_of_hom φ hne⟩

theorem Forms.determinant (h : Forms π D H l) (hs : SNC π D) :
    Approximable (logCanonical π D ^ l / H) := by
  obtain ⟨n,hd,C,ω,x,hi,hC⟩ := h
  have hn : SNCN π D n := ⟨hs,hs.smooth,hd⟩
  have hm : Eff (logCanonical π D / ∏ i, C i) := by
    rw [div_eq_mul_inv, (hn.logCanonical_iso.mul (.refl _)).eff_iff, ← div_eq_mul_inv]
    exact LogDifferential.eff_det_of_forms hn.logCot ω hi
  have hp := hC.mul_eff (hm.pow l)
  rw [div_pow,mul_comm,div_mul_div_cancel] at hp
  exact hp

variable [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral Y] [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- With a uniform comparison exponent `l`, the depth `l * s` suffices.
The pulled-back line on the base may be any big line satisfying the indicated twist. -/
theorem big_of_approximation (μ : X ⟶ Y) [IsDominant μ]
    (halg : letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn)
    {K B : X.Line} {L R : Y.Line} (hl : 0 < l) (hs : 0 < s) (hL : Big (L ^ s / R))
    (hram : Eff (μ.lineMap R / B ^ (l * s)))
    (hlog : Approximable ((K * B) ^ l / μ.lineMap L)) : Big K := by
  have hp := hL.pull_algebraic μ halg
  rw [map_div,map_pow] at hp
  have ht := hp.mul_eff hram
  rw [div_mul_div_cancel] at ht
  have hb := hlog.big_mul_pow ht s
  rw [div_pow, mul_comm, div_mul_div_cancel, ← pow_mul, mul_pow, mul_div_cancel_right] at hb
  exact hb.of_pow (Nat.mul_pos hl hs)

theorem big_of_forms {f : Y ⟶ Sp k} (μ : X ⟶ Y) [IsDominant μ]
    (halg : letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn)
    {L R : Y.Line} (hl : 0 < l) (hs : 0 < s) (hL : Big (L ^ s / R))
    (hD : SNC (μ ≫ f) D) (hram : Eff (μ.lineMap R / boundaryLine D ^ (l * s)))
    (h : Forms (μ ≫ f) D (μ.lineMap L) l) : Big (canonical (μ ≫ f)) :=
  big_of_approximation μ halg hl hs hL hram (h.determinant hD)

#print axioms Approximable.big_mul_pow
#print axioms Forms.of_section
#print axioms Forms.determinant
#print axioms big_of_approximation
#print axioms big_of_forms
end
end Positive.Active
