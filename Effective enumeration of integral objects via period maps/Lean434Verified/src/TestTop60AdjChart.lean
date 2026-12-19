import TestTop60AdjStalk
import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-! Real SNC coordinates give both bases required by closed adjunction. -/
noncomputable section
namespace Q478.Top60.Adj
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000

variable {X Z S : Scheme.{0}} (π : X ⟶ S) (i : Z ⟶ X)
    {ι I : Type} [Fintype I] {D : ι → X.IdealSheafData} {j : I → ι} {d n : ℕ}

abbrev fam : LogFam (.units S) := ⟨.units X, LogSch.unitsMap π⟩
abbrev forms (d : ℕ) : ModSh.{0,0,0} X.𝒪 := (fam π).diff.piece (d : ℤ)

def closedMap : (fam (i ≫ π)).Map (fam π) (𝟙 (LogSch.units S)) where
  hom := LogSch.unitsMap i
  w := by
    change LogSch.unitsMap i ≫ LogSch.unitsMap π = LogSch.unitsMap (i ≫ π) ≫ _
    rw [Category.comp_id, LogSch.unitsMap_comp]

omit [Fintype I] in
lemma complete_chart {x : X} (hd : π.rdim x = d) (hn : d = n + Nat.card I)
    {t : I → X.Os x} (ht : π.Coord x t) :
    ∃ s : Fin n → X.Os x, π.Chart x (Sum.elim t s) := by
  rw [show n = π.rdim x - Nat.card I by omega]
  exact ht.exists_chart

lemma product_span {x : X} {t : I → X.Os x}
    (he : ∀ k, (D (j k)).stalk x = Ideal.span {t k}) :
    (∏ k, D (j k)).stalk x = Ideal.span {∏ k, t k} := by
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun k _ ↦ he k

variable [IsClosedImmersion i]

omit [Fintype I] in
lemma image_support (hk : i.ker = ⨆ k, D (j k)) (z : Z) : i z ∈ (⨆ k, D (j k)).support := by
  rw [← hk]
  exact i.support_ker.ge (subset_closure ⟨z,rfl⟩)

/-- The same lifts serve as the ambient complementary coordinates and as
coordinates on the possibly disconnected scheme-theoretic intersection. -/
theorem quotient_chart (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    {z : Z} {t : I → X.Os (i z)} {s : Fin n → X.Os (i z)}
    (hker : i.ker.stalk (i z) = Ideal.span (Set.range t))
    (hc : π.Chart (i z) (Sum.elim t s)) :
    (i ≫ π).Chart z (i.mapOs z ∘ s) := by
  have fp : i.FPAt z := Scheme.Hom.fpAt_iff_fgAt_ker.mpr (by
    rw [hk]
    exact fgAt_iSup fun k ↦ (h.sncAt _).fgAt (j k))
  apply (hc.coord.closed_sum fp hker).chart
  have he := (h.sncAt (i z)).rdim_stratum_range hj hk
  have hd := hc.rdim
  rw [Nat.card_sum, Nat.card_fin] at hd
  rw [Nat.card_fin]
  omega

/-- The stalk isomorphism from SNC and the kernel identity alone, with
an arbitrary generator of the product ideal. No properness is used. -/
theorem snc_stalk (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    (z : Z) (hd : π.rdim (i z) = d) (e : (I ⊕ Fin n) ≃ Fin d)
    {a : X.Os (i z)} (ha : (∏ k, D (j k)).stalk (i z) = Ideal.span {a}) :
    ∃! R : forms π d (i z) →ₛₗ[i.mapOs z] forms (i ≫ π) n z, IsBC (i.mapOs z) R ∧
      Formula ((fam π).diff.stalk (i z)) ((fam (i ≫ π)).diff.stalk z) (i.mapOs z) e
        (fun k ↦ (D (j k)).stalk (i z)) a R := by
  obtain ⟨t,ht,he,hker⟩ := (h.sncAt _).exists_coord_range hj (image_support i hk z)
  rw [← hk] at hker
  have hn : d = n + Nat.card I := by
    simpa only [Nat.card_sum, Nat.card_fin, add_comm n] using (Nat.card_congr e).symm
  obtain ⟨s,hc⟩ := complete_chart π hd hn ht
  have hq := quotient_chart π i h hj hk hker hc
  have hz (k) : i.mapOs z (t k) = 0 := by
    rw [← RingHom.mem_ker, ← i.stalk_ker, hker]
    exact Ideal.subset_span (Set.mem_range_self k)
  have sx := LogSch.unitsMap_strict π (i z)
  have sz := LogSch.unitsMap_strict (i ≫ π) z
  exact stalk_adjunction _ _ _ ((closedMap π i).allows z).omegaMap
    ((closedMap π i).allows z).omegaMap_dx e _ _ t s he
    (fun k ↦ ((h.isCartier (j k)).principal _).of_le_span (he k).le) hz
    ((product_span he).symm.trans ha) ((fam π).strictBasis sx hc)
    ((fam π).strictBasis_apply sx hc) ((fam (i ≫ π)).strictBasis sz hq)
    ((fam (i ≫ π)).strictBasis_apply sz hq)

end Q478.Top60.Adj
