module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcTransfer
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import all OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcCriterion
import OAI.NumberTheory.Vojta.Geometry.Arc.EffectivityTheorem
import OAI.NumberTheory.Vojta.Geometry.Arc.DeterminantBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate

/-! # The arc inequality for an arbitrary covariant tensor

We use the valuation comparison of `OAI...DenseOpen.ArcCriterion` (in particular
`ArcBridge.coords` and `ArcBridge.conclude`) directly on a multilinear map.
There is no polarization, symmetry restriction or diagonal nonvanishing hypothesis.
The valuation data below specialize the construction in `DenseOpen.arc` to N = 1.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry
open DenseOpen DenseOpen.ArcBridge
namespace Positive.Active.Deng
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6000
variable {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
  {π : Y ⟶ Sp k} [IsProjective π] {D : Set Y} {H : Y.Line} {m : ℕ}

/-- The full arc slope inequality, without a residual invariant-theory or
filtration hypothesis. -/
private theorem slope : Arc.Claim :=
  Arc.arc InvariantTheory.tensorPrinciple Arc.HeightFiltration.cheapDeterminant

/-- The normalized tensor cost need only be checked on derivations preserving
local regular functions. This form is tailored to ordinary cotangent tensors. -/
public theorem arc_big_of_regular_tensor (hs : SNC π D) (hH : Big H) :
    letI := π.spFn.toAlgebra
    ∀ t : MultilinearMap Y.Fn (fun _ : Fin m => Derivation k Y.Fn Y.Fn) Y.Fn,
      t ≠ 0 → (∀ (y : Y) (v : Fin m → Derivation k Y.Fn Y.Fn),
        (∀ i f, f ∈ Y.fnLocal y → v i f ∈ Y.fnLocal y) →
        (H.coeff y)⁻¹ * t v ∈ Y.fnLocal y) → Big (logCanonical π D) := by
  let := π.spFn.toAlgebra
  intro t ht cost
  have := hs.smooth
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := charZero_of_injective_algebraMap (algebraMap k Y.Fn).injective
  obtain ⟨n,b,c,hd,hc,hgen⟩ := chartGeneratorThm hs
  choose z hz using fun y => hs.exists_logChart y (hd y)
  choose e he using fun y => (hz y).dlog_basis
  have preserves (y : Y) (i : Fin n) (f : Y.Fn) (hf : f ∈ Y.fnLocal y) :
      Tangent.dual (e y) i f ∈ Y.fnLocal y := by
    let := (π.spOs y).toAlgebra
    have : IsScalarTower k (Y.Os y) Y.Fn :=
      .of_algebraMap_eq fun a => (π.toFn_spOs y a).symm
    exact @Tangent.dual_preserves k Y.Fn _ _ _ _ _ _ (e y) _ _ _ _ this (z y)
      (hz y).formallyEtale (he y) i f hf
  have hσ := cuts_boundary hs.isCartier
  have hne : Y.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero (hσ.regular hs.isCartier (genericPoint Y))
  obtain ⟨ι, _, x, i₀, B, p, q, h₀, hx, hp, hxp, hqB, hq, hxq, hpq⟩ := coords π hσ.reg hne
  have eqn (y : Y) : ∃ u : (Y.Os y)ˣ,
      x (q y) / x (p y) = Y.toFn y ((∏ i, z y i) * u.val) := by
    obtain ⟨u, hu⟩ := hpq y
    obtain ⟨w, hw⟩ := ((hz y).associated hs.isCartier).symm
    exact ⟨w * u, by rw [Units.val_mul, ← mul_assoc, hw, ← hu]⟩
  have hb (y : Y) (i) : e y i = dlog k (Y.toFn y (z y i)) := he y i
  let S : Arc.Data k Y.Fn ι (Place Y) :=
    { x := x, one := i₀, x_one := h₀, gen := hx, B := B
      good := Good, O := Place.O
      base_mem := fun v a => v.includesLocal (π.spFn_mem _ a)
      cover := cover_places π
      p := fun v => p v.y
      xp_ne := fun v => hp v.y
      xp_pivot := fun v i => v.includesLocal (hxp _ i)
      q := fun v => q v.y
      q_mem := fun v => hqB v.y
      xq_ne := fun v => hq v.y
      xq_pivot := fun v i hi => v.includesLocal (hxq _ i hi)
      r := n, e := fun v => Tangent.dual (e v.y)
      y := fun v i => Y.toFn v.y (z v.y i)
      y_ne := fun v => (hz v.y).toFn_ne_zero
      y_mem := fun v _ => v.includesLocal (Y.toFn_mem ..)
      y_inv_mem := fun v => inv_coord v _ (eqn _) (hp _) (hq _)
      dlog_y := fun v => Tangent.dual_log (hb v.y)
      good_mem := fun v hv i f hf =>
        v.includesLocal (preserves v.y i f ((mem_of_good hv _).mp hf))
      good_boundary := by
        intro v _ i
        obtain ⟨u, hu⟩ := eqn v.y
        rw [hu, map_mul, map_prod]
        exact v.includesLocal (Tangent.dual_log_prod (hb v.y) _ i (preserves _ i)
          (Y.toFn_mem ..) (Y.toFn_inv_mem u.isUnit))
      h := fun v => H.coeff v.y
      h_ne := fun _ => H.coeff_ne_zero _
      big := big_local hH
      d := m, t := t, t_ne := ht, N := 1
      t_cost := by
        intro v i
        rw [pow_one]
        exact v.includesLocal (cost v.y _ (fun j => preserves v.y (i j))) }
  obtain ⟨r,C,hr,hC,hval⟩ := slope S (m+1)
    (show m < 1 * (m+1) by simp) (Tangent.dual b)
  refine (big_iff_exists_qEff_div hH).mpr ⟨m+1, Nat.succ_pos _, ?_⟩
  refine conclude π _ _ _ c hc (fun y => b.det (e y))
    (fun y => (b.isUnit_det _).ne_zero) ?_ ⟨r,C,hr,hC,?_⟩
  · intro y
    obtain ⟨u,hu,hu'⟩ := hgen y (z y) (hz y)
    rw [funext (he y), ← hu']
    exact hu.regular
  · intro v hv
    rw [← Tangent.dual_det]
    exact hval v hv

/-- No boundary contribution remains for the empty pair. -/
public theorem arc_big_canonical [Smooth π] (hH : Big H) :
    letI := π.spFn.toAlgebra
    ∀ t : MultilinearMap Y.Fn (fun _ : Fin m => Derivation k Y.Fn Y.Fn) Y.Fn,
      t ≠ 0 → (∀ (y : Y) (v : Fin m → Derivation k Y.Fn Y.Fn),
        (∀ i f, f ∈ Y.fnLocal y → v i f ∈ Y.fnLocal y) →
        (H.coeff y)⁻¹ * t v ∈ Y.fnLocal y) → Big (canonical π) := by
  let := π.spFn.toAlgebra
  intro t ht cost
  have h := arc_big_of_regular_tensor (snc_empty π) hH t ht cost
  have hu := (Isomorphic.refl (canonical π)).mul boundaryLine_empty
  simpa only [mul_one] using h.of_isomorphic hu

#print axioms arc_big_of_regular_tensor
#print axioms arc_big_canonical
end Positive.Active.Deng
end
