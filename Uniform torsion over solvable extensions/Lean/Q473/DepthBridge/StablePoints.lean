import Q473.DepthBridge.LayerPoints
import Q473.PrimeBridge.Both
import Q473.ModelBridge.MemberOpen

noncomputable section

namespace Q473.DepthBridge

open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety

/-- The subgroup of geometric points specified by the chosen residue subgroup. -/
def stablePointGroup {p : ℕ} {I N X : Type} [AddCommGroup X]
    (C : LayerCoordinates p N X) (k : ℕ) (W : AddSubgroup (I × N → ZMod (p ^ k))) :
    AddSubgroup (I → X) :=
  W.map (powerPoint C k)

/-- Inverting the coordinates intertwines the reduced Tate representation
with the original action on points. -/
theorem layerPoint_representation_action {p : ℕ} [Fact p.Prime]
    {N X : Type} [Fintype N] [DecidableEq N] [AddCommGroup X]
    (Γ : Type*) [Group Γ] [DistribMulAction Γ X] (C : LayerCoordinates p N X)
    (k : ℕ) (hk : 0 < k) (z : Γ) (v : N → ZMod (p ^ k)) :
    layerPoint C k (((LayerCoordinates.representation Γ C z).val.map
      (PadicInt.toZModPow k)).mulVec v) =
      z • layerPoint C k v := by
  let y : killedBy X p k := ⟨z • layerPoint C k v, by
    change (p ^ k) • (z • layerPoint C k v) = 0
    rw [smul_comm (p ^ k) z, layerPoint_killed, smul_zero]⟩
  have hy : z • (((C.coord k hk).symm v).val : X) = (y : X) :=
    congrArg (fun t : X => z • t) (layerPoint_pos C k hk v).symm
  have heq := LayerCoordinates.representation_apply Γ C k hk z ((C.coord k hk).symm v) y hy
  rw [AddEquiv.apply_symm_apply] at heq
  rw [heq]
  exact (layerPoint_pos C k hk _).trans
    (congrArg Subtype.val ((C.coord k hk).symm_apply_apply y))

/-- A stable inverse image in the integral lattice gives a subgroup of the
power of the geometric point group invariant over the specified field. -/
theorem stablePointGroup_invariant {g d : ℕ} {H : Member g d → Type}
    [∀ i, AddCommGroup (H i)]
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (V : Subgroup (memberEndGroup i))
    (F : IntermediateField i.K (AlgebraicClosure i.K))
    (hF : F.fixingSubgroup = V.map (memberEndGroup i).subtype) (r : ℕ) :
    letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
    ∀ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
    (∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
    (∀ z ∈ V, Set.MapsTo (familyRepresentation (fun i => memberEndGroup i) E i p c z • ·) S S) →
    ∀ z ∈ F.fixingSubgroup, Set.MapsTo
      (fun (x : Fin r → i.variety.Points) j => (show Gal i.K from z) • x j)
      (stablePointGroup (E i p c) k W : Set (Fin r → i.variety.Points))
      (stablePointGroup (E i p c) k W : Set (Fin r → i.variety.Points)) := by
  letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  intro k hk S W hS hstable z hz x hx
  rw [hF] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ W, powerPoint (E i p c) k w = x := hx
  obtain ⟨v, rfl⟩ := padicReduction_surjective p (Fin r × Fin (2*g)) k w
  let τ := familyRepresentation (fun i => memberEndGroup i) E i p c u
  refine ⟨padicReduction p (Fin r × Fin (2*g)) k (τ • v),
    (hS _).mpr (hstable u hu ((hS v).mp hw)), ?_⟩
  funext j
  change layerPoint (E i p c) k (padicReduction p (Fin (2*g)) k
    (τ • padicBlock p (Fin (2*g)) v j)) =
    u.val • layerPoint (E i p c) k (padicReduction p (Fin (2*g)) k
      (padicBlock p (Fin (2*g)) v j))
  rw [glReduction_apply]
  exact layerPoint_representation_action (Gal i.K) (E i p c) k hk u.val _

end Q473.DepthBridge
