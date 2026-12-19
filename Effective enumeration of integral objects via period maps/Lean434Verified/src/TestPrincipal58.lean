import ResolutionGlue
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-! Principalization on a smooth quasi-projective scheme. The input is an ideal,
not a reduced centre. No regularity of the blowup is assumed. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6000
variable {Y Z : Scheme.{0}} {k : Type} [Field k] [CharZero k]

/-- The second modification need not be flat. Pull back the actual generator,
not a claim of regularity of its image. -/
theorem principal_after_blowup (K : Y.IdealSheafData) (r : Z ⟶ K.blowup) (z : Z) :
    ∃ a, (K.comap (r ≫ K.π)).stalk z = Ideal.span {a} := by
  obtain ⟨a, _, ha⟩ := K.isBlowup_π.isCartier.exists_stalk (r z)
  rw [comap_comp, stalk_comap, ha, Ideal.map_span, image_singleton]
  exact ⟨_, rfl⟩

/-- Blow up the full ideal, then resolve relative to its entire complement.
The equality is in `IdealSheafData`, with positive multiplicities. -/
theorem principalize (ρ : Y ⟶ Sp k) [IsQuasiProjective ρ] [Smooth ρ]
    (K : Y.IdealSheafData) (dense : Dense (K.support.compl : Set Y)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ Y), IsProjective q ∧ Surjective q ∧ Birat q ∧
      (K.comap q).IsCartier ∧
      ∃ (n : ℕ) (D : Fin n → Z.IdealSheafData) (m : Fin n → ℕ), (q ≫ ρ).SNC D ∧
        (∀ i, IsIrreducible ((D i).support : Set Z)) ∧ (∀ i, 0 < m i) ∧
        K.comap q = ∏ i, D i ^ m i ∧
        ∀ z : Z, q z ∈ K.support ↔ ∃ i, z ∈ (D i).support := by
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hb := K.isBlowup_π
  have := hb.isProjective K.fg ρ
  have := hb.isQuasiProjective_comp K.fg ρ
  let U : Y.Opens := K.support.compl
  let V := K.π ⁻¹ᵁ U
  have := hb.isIso_restrict U (fun _ hu ↦ hu)
  have : IsDominant U.ι := ⟨by rw [DenseRange, U.range_ι]; exact dense⟩
  have ho : IsOpenImmersion (V.ι ≫ K.π) := by rw [← morphismRestrict_ι]; infer_instance
  have hd : IsDominant (V.ι ≫ K.π) := by rw [← morphismRestrict_ι]; infer_instance
  have dv : DenseRange V.ι := by
    rw [DenseRange, V.range_ι]
    have h := hb.isCartier.dense_compl
    rw [support_comap] at h
    exact h
  have sm : Smooth (V.ι ≫ K.π ≫ ρ) := by rw [← Category.assoc]; infer_instance
  obtain ⟨M,r,hr,_⟩ := resolve_open V.ι (K.π ≫ ρ) sm dv
  let q := r ≫ K.π
  have hq : M.j ≫ q = V.ι ≫ K.π := by rw [show q = r ≫ K.π from rfl, ← Category.assoc, hr.comm]
  have : IsDominant M.j := ⟨M.dense⟩
  have bq : Birat q := ⟨_, M.j, inferInstance, inferInstance, by rw [hq]; exact ho,
    by rw [hq]; exact hd⟩
  have := hr.projective
  have proj : IsProjective q := IsProjective.comp r K.π
  have := IsProjective.isProper q
  have cover (z : M.Y) : q z ∈ K.support ↔ ∃ i, z ∈ (M.V i).support := by
    have e : q z ∉ K.support ↔ ∀ i, z ∉ (M.V i).support := by
      rw [← M.range, ← hr.preimage, V.range_ι]; rfl
    simpa only [not_not, not_forall] using not_congr e
  have hs : ((K.comap q).support : Set M.Y) = ⋃ i, ((M.V i).support : Set M.Y) := by
    rw [support_comap]
    ext z
    rw [mem_iUnion]; exact cover z
  have hp := principal_after_blowup K r
  have := LocallyOfFiniteType.isLocallyNoetherian M.π
  have hc := isCartier_of_support M.snc.isCartier hs.le hp
  obtain ⟨m, pos, eq⟩ := M.snc.exists_decomposition M.irreducible (K.comap q) hp hs
  refine ⟨M.Y, q, proj, bq.surjective, bq, hc, M.n, M.V, m, ?_, M.irreducible, pos, eq, cover⟩
  rw [show q = r ≫ K.π from rfl, Category.assoc, hr.over]
  exact M.snc

#print axioms principal_after_blowup
#print axioms principalize
end Q478.Principal58
