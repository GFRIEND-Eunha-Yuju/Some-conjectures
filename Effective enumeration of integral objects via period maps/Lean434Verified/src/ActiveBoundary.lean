import PositiveBigMultiplicity

/-! # The ramification inequality on the nontrivial part of the boundary

In the argument of Deng, Claim 6.2, a component with trivial local
monodromy is omitted.  The pullback still contains those components but
there is no lower bound on their multiplicity apart from positivity.
The final lemma isolates the additional positivity needed *after* extension.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Scheme.IdealSheafData Filter
namespace Positive.Active
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : Y ⟶ Sp k} {D : Set Y}
  {n m : ℕ} {E : Fin n → X.IdealSheafData} {a : Fin n → ℕ}
  {γ : Type} [Fintype γ]

/-- The reduced union of the selected components, including the empty union. -/
def locus (E : Fin n → X.IdealSheafData) (σ : γ ↪ Fin n) : Set X :=
  {x | ∃ i, x ∈ (E (σ i)).support}

omit [Fintype γ] in
lemma snc {p : X ⟶ Sp k} (hs : p.SNC E) (σ : γ ↪ Fin n) : SNC p (locus E σ) :=
  ⟨γ, E ∘ σ, hs.restrict σ.injective, fun _ => Iff.rfl⟩

lemma ideal_eq {p : X ⟶ Sp k} (hs : p.SNC E) (σ : γ ↪ Fin n) :
    boundaryIdeal (locus E σ) = ∏ i, E (σ i) :=
  boundaryIdeal_eq_prod (hs.restrict σ.injective) (fun _ => Iff.rfl)

theorem ideal_le (μ : X ⟶ Y) (he : (μ ≫ π).SNC E)
    (eq : (boundaryIdeal D).comap μ = ∏ i, E i ^ a i) (σ : γ ↪ Fin n)
    (hm : ∀ i, m ≤ a (σ i)) :
    (boundaryIdeal D).comap μ ≤ boundaryIdeal (locus E σ) ^ m := by
  classical
  have hd := Finset.prod_dvd_prod_of_subset (Finset.univ.map σ) Finset.univ
    (fun i => E i ^ a i) (Finset.subset_univ _)
  rw [Finset.prod_map] at hd
  have hd' : (∏ i, E (σ i)) ^ m ∣ ∏ i, E i ^ a i := by
    apply dvd_trans _ hd
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact pow_dvd_pow _ (hm i)
  obtain ⟨F,hF⟩ := hd'
  rw [eq, ideal_eq he σ, hF, le_iff_stalk]
  intro x
  rw [stalk_mul]
  exact Ideal.mul_le_left

/-- Effectivity does not require equality of the reduced inverse image and
our selected boundary. An off-boundary point detects the nonzero section. -/
theorem effective_of_ideal (μ : X ⟶ Y) {B : Set X} (h : NC π D)
    (hb : SNC (μ ≫ π) B) (hx : ∃ x, μ x ∉ D)
    (hle : (boundaryIdeal D).comap μ ≤ boundaryIdeal B ^ m) :
    Eff (μ.lineMap (boundaryLine D) / boundaryLine B ^ m) := by
  obtain ⟨u,hu,eq,_⟩ := ((cuts_boundary hb.nc.isCartier).pow m).exists_quotient
    ((cuts_boundary h.isCartier).comap μ) (hb.nc.isCartier.pow m) hle
  obtain ⟨x,hx⟩ := hx
  refine ⟨u,hu,x,?_⟩
  have ht := (((cuts_boundary h.isCartier).comap μ).isUnit_iff (x := x)).mpr
    (fun hx' => hx ((mem_support_boundaryIdeal h.isClosed).mp
      ((mem_support_comap _ _ _).mp hx')))
  rw [← eq, Pi.mul_apply] at ht
  exact (IsUnit.mul_iff.mp ht).2

theorem ramification (μ : X ⟶ Y) (h : NC π D) (hx : ∃ x, μ x ∉ D)
    (he : (μ ≫ π).SNC E) (eq : (boundaryIdeal D).comap μ = ∏ i, E i ^ a i)
    (σ : γ ↪ Fin n) (hm : ∀ i, m ≤ a (σ i)) :
    Eff (μ.lineMap (boundaryLine D) / boundaryLine (locus E σ) ^ m) :=
  effective_of_ideal μ h (snc he σ) hx (ideal_le μ he eq σ hm)

variable [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral Y] [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- Given a big line on the base, choose a depth before choosing the cover.
A positive power of the log canonical line with poles **only** along the
selected components must dominate the pulled back line. This is a separate
hypothesis; the usual full-boundary discrepancy formula does not give it. -/
theorem big_target (μ : X ⟶ Y) [IsDominant μ]
    (halg : letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn)
    {L : Y.Line} {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (hL : Big (L ^ s / boundaryLine D)) (h : NC π D) (hx : ∃ x, μ x ∉ D)
    (he : (μ ≫ π).SNC E) (eq : (boundaryIdeal D).comap μ = ∏ i, E i ^ a i)
    (σ : γ ↪ Fin n) (hm : ∀ i, l * s ≤ a (σ i))
    (hlog : Eff (logCanonical (μ ≫ π) (locus E σ) ^ l / μ.lineMap L)) :
    Big (canonical (μ ≫ π)) := by
  have hr := ramification μ h hx he eq σ hm
  rw [pow_mul] at hr
  apply (big_pow_iff hl).mp
  apply big_log_of_eff hs hL μ halg (B := boundaryLine (locus E σ) ^ l) _ hr
  rw [← mul_pow]
  exact hlog

#print axioms snc
#print axioms ideal_eq
#print axioms ideal_le
#print axioms effective_of_ideal
#print axioms ramification
#print axioms big_target
end
end Positive.Active
