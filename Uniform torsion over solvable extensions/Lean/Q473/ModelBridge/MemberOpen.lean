import Q473.ModelBridge.MemberField
import Q473.ModelBridge.EndRelative

/-! The subgroup fixing all geometric endomorphisms, and the fields
corresponding to its relatively open subgroups in the Tate argument. -/

noncomputable section
namespace Q473.ModelBridge

open Q473.Main Q473.Variety

variable {g d : ℕ}

def memberEndAction (i : Member g d) :
    Gal i.K →* (MemberOrder i ≃ₗ[ℤ] MemberOrder i) :=
  endGalois (geometricEndRing i.variety).subtype
    (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes i.variety).stable

def memberEndGroup (i : Member g d) : Subgroup (Gal i.K) :=
  (memberEndAction i).ker

theorem memberEndGroup_commutes (i : Member g d) (σ : Gal i.K)
    (hσ : σ ∈ memberEndGroup i) (r : MemberOrder i) (x : i.variety.Points) :
    r.val (σ • x) = σ • r.val x := by
  have he : memberEndAction i σ = 1 := hσ
  have hc : (memberEndAction i σ r).val (σ • x) = σ • r.val x :=
    endGalois_apply (geometricEndRing i.variety).subtype
      (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes i.variety).stable σ r x
  rw [he] at hc
  exact hc

variable {H : Type} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]

theorem memberEndGroup_bound (i : Member g d)
    (ρ : MemberOrder i →+* Module.End ℤ H) (hf : Function.Injective ρ)
    (hdim : Module.finrank ℤ H = 2 * g) :
    IsOpen (memberEndGroup i : Set (Gal i.K)) ∧
      (memberEndGroup i).index ≤ 3 ^ ((2 * g) ^ 4) := by
  obtain ⟨hfin, hfree⟩ := end_finite_free ρ hf
  let α : (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      (MemberOrder i ≃ₗ[ℤ] MemberOrder i) := memberEndAction i
  have hop : IsOpen (α.ker : Set (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)) := by
    letI : MulAction (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) i.variety.Points :=
      inferInstanceAs (MulAction (Gal i.K) i.variety.Points)
    exact open_kernel_of_geometric_action
      (G := AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) (M := i.variety.Points)
      (fun x => i.variety.point_stabilizer_isOpen x) (geometricEndRing i.variety).subtype
      (fun _ _ h => Subtype.ext h) α
      (fun σ r x => endGalois_apply (geometricEndRing i.variety).subtype
        (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes i.variety).stable σ r x)
  have : Finite α.range := end_action_finite_range α hop
  refine ⟨hop, ?_⟩
  change α.ker.index ≤ _
  rw [Subgroup.index_ker]
  exact end_action_card_le α (endRank_le g ρ hf hdim)

theorem member_relative_field (i : Member g d)
    (ρ : MemberOrder i →+* Module.End ℤ H) (hf : Function.Injective ρ)
    (hdim : Module.finrank ℤ H = 2 * g) {B : ℕ}
    (V : Subgroup (memberEndGroup i)) (hv : IsOpen (V : Set (memberEndGroup i)))
    (hi : V.index ≤ B) :
    ∃ F : IntermediateField i.K (AlgebraicClosure i.K),
      FiniteDimensional i.K F ∧
      Module.finrank ℚ F ≤ d * (3 ^ ((2 * g) ^ 4) * B) ∧
      F.fixingSubgroup = V.map (memberEndGroup i).subtype ∧
      fixedEndRing i.variety F = geometricEndRing i.variety := by
  obtain ⟨hop, hindex⟩ := memberEndGroup_bound i ρ hf hdim
  let Γ : Subgroup (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) := memberEndGroup i
  obtain ⟨F, hF, _, hdeg, hfix⟩ :=
    end_relative_field (B := B) (C := 3 ^ ((2 * g) ^ 4)) Γ hop hindex V hv hi
  refine ⟨F, hF, hdeg.trans (Nat.mul_le_mul_right _ i.degree), hfix, ?_⟩
  apply SetLike.ext
  intro f
  refine ⟨fun h => h.1, fun hf' => ⟨hf', ?_⟩⟩
  intro σ hσ x
  rw [hfix] at hσ
  obtain ⟨τ, _, rfl⟩ := hσ
  exact memberEndGroup_commutes i τ.val τ.property ⟨f, hf'⟩ x

end Q473.ModelBridge
