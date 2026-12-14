import Q473.DepthBridge.Witness
import Q473.DepthBridge.Concrete
import Q473.DepthBridge.ThickeningKernel
import Q473.Main.Family

namespace Q473.DepthBridge

open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit

universe v

variable {g d : ℕ} {R H : Member g d → Type}
  [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])

/-- The product orders are chosen for bounded dimension and bounded field
index, before the prime, the member and the finite subgroup are selected. -/
def TateAllLevels : Prop :=
  ∀ a B : ℕ, 0 < a → 0 < B →
    ∃ (J : Type v) (T : J → Type) (_ : ∀ j, Ring (T j))
      (_ : ∀ j, Module.Free ℤ (T j)) (_ : ∀ j, Module.Finite ℤ (T j))
      (s : Set J), s.Finite ∧
      (∀ j, ∃ l ∈ s, Nonempty (T j ≃+* T l)) ∧
      (∀ l ∈ s, JordanZassenhaus.{0} ((T l)ᵐᵒᵖ × (T l)ᵐᵒᵖ)
        (Fin (Module.finrank ℤ (T l)))) ∧
      ∀ (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)),
      ∀ V : Subgroup (Γ i), IsOpen (V : Set (Γ i)) → 0 < V.index → V.index ≤ B →
      ∀ r : ℕ, 0 < r → r ≤ a →
      letI := padicBlockAction p (Fin (2*g))
        (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
      ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
        (∃ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
          ∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
        (∀ z ∈ V, Set.MapsTo (τ i p c z • ·) S S) →
        ∃ j, TateQuotient (ρ i) c S k (r*g) (T j)

theorem cornerWitnesses_of_tate_quotients
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : TateAllLevels.{v} ρ Γ τ)
    (p : ℕ) [Fact p.Prime] :
    CornerWitnesses.{1,0,v} ρ (fun i => τ i p) := by
  intro r B hr hB
  obtain ⟨J, T, hT, hf, hfin, s, hs, rings, jz, hquot⟩ := hq r B hr hB
  refine ⟨J, T, hT, hf, hfin, s, hs, rings, jz, ?_⟩
  intro i c U hU hpos hindex hopen W k hk S hstable
  let V := (U.comap (τ i p c).range.subtype).comap (τ i p c).rangeRestrict
  have hVi : V.index = U.relIndex (τ i p c).range :=
    (U.comap (τ i p c).range.subtype).index_comap_of_surjective
      (τ i p c).rangeRestrict_surjective
  have hVr : Continuous (τ i p c).rangeRestrict :=
    (hτ i p c).subtype_mk (fun z => ⟨z, rfl⟩)
  have hVo : IsOpen (V : Set (Γ i)) := hopen.preimage hVr
  obtain ⟨L, hL, _⟩ := exists_thickeningKernel p (Fin (2*g)) r k W
  obtain ⟨j, hj⟩ := hquot i p c V hVo (hVi.symm ▸ hpos) (hVi.symm ▸ hindex)
    r hr le_rfl k hk S ⟨L, hL⟩ (fun z hz => hstable (τ i p c z) hz)
  exact ⟨j, hj.toCornerQuotient⟩

theorem primary_of_tate_quotients
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : TateAllLevels.{v} ρ Γ τ)
    (e : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → ∀ n : ℕ, 0 < n →
      (killedBy i.variety.Points p n →+ (Fin (2*g) → ZMod (p ^ n))))
    (he : ∀ i (p : ℕ) [Fact p.Prime] c n hn, Function.Injective (e i p c n hn))
    (hrep : ∀ i (p : ℕ) [Fact p.Prime] c n hn (z : Γ i)
      (x y : killedBy i.variety.Points p n),
      z • (x : i.variety.Points) = (y : i.variety.Points) →
      ((τ i p c z).val.map (PadicInt.toZModPow n)).mulVec (e i p c n hn x) = e i p c n hn y)
    (p : ℕ) [Fact p.Prime] (h : ℕ) :
    ∃ B, Primary g d p h B := by
  obtain ⟨B, hb⟩ := uniform_depth_of_geometric_family
    (X := fun i : Member g d => i.variety.Points) (Γ := fun i => ↥(Γ i))
    ρ b s hs rings jz geom (fun i => τ i p)
    (cornerWitnesses_of_tate_quotients ρ Γ τ hτ hq p)
    (fun i => e i p) (fun i => he i p) (fun i => hrep i p) h
  refine ⟨B, ?_⟩
  intro i k x hfixed hk
  refine hb i k x ?_ hk
  intro z hz
  exact hfixed z.val (Subgroup.map_derivedSeries_le_derivedSeries
    (Γ i).subtype h ⟨z, hz, rfl⟩)

end Q473.DepthBridge
