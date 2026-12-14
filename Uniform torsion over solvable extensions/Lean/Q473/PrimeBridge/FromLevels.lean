import Q473.PrimeBridge.Tower
import Q473.PrimeBridge.Compatibility
import Q473.PrimeBridge.MatrixLift
import Q473.PrimeBridge.LocallyFixed
import Q473.PrimeBridge.ContinuousMatrix
import Q473.Main.Claims

/-! Compatible torsion coordinates determine a continuous p-adic action. -/
noncomputable section
namespace Q473.PrimeBridge

open Q473.Main Q473.DepthBridge

namespace LayerCoordinates

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]
  [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]
  (E : LayerCoordinates p N X)

theorem exists_representation :
    ∃ τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p],
      ∀ (n : ℕ) (hn : 0 < n) (z : Γ),
      (τ z).val.map (PadicInt.toZModPow n) = finiteMatrix (E.coord n hn) z := by
  refine exists_tate_matrix (fun n hn z => finiteMatrix (E.coord n hn) z)
    (fun n hn => finiteMatrix_one (Γ := Γ) (E.coord n hn))
    (fun n hn z w => finiteMatrix_mul (E.coord n hn) z w) ?_
  intro m n hm hmn z a b
  exact finiteMatrix_castHom E.coord
    (fun {m n} hmn hm _ => E.compatible m n hm hmn)
    hmn hm (lt_of_lt_of_le hm hmn) z a b

def representation : Γ →* Matrix.GeneralLinearGroup N ℤ_[p] :=
  Classical.choose (exists_representation Γ E)

theorem representation_apply (n : ℕ) (hn : 0 < n) (z : Γ)
    (x y : killedBy X p n) (h : z • (x : X) = (y : X)) :
    ((representation Γ E z).val.map (PadicInt.toZModPow n)).mulVec (E.coord n hn x) =
      E.coord n hn y := by
  have hm : (representation Γ E z).val.map (PadicInt.toZModPow n) =
      finiteMatrix (E.coord n hn) z :=
    Classical.choose_spec (exists_representation Γ E) n hn z
  rw [hm]
  exact finiteMatrix_apply (E.coord n hn) z x y h

theorem continuous_representation [TopologicalSpace Γ] [hgroup : IsTopologicalGroup Γ]
    (ho : ∀ x : X, IsOpen {z : Γ | z • x = x}) :
    Continuous (representation Γ E) := by
  apply continuous_tate_of_levelwise
  intro z n hn
  exact eventually_level_matrix_eq (representation Γ E) n (E.coord n hn).toAddMonoidHom
    (E.coord n hn).surjective ho (representation_apply Γ E n hn) z

end LayerCoordinates

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
  (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)

def familyRepresentation (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) :
    Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p] :=
  (LayerCoordinates.representation (Gal i.K) (E i p c)).comp (Γ i).subtype

theorem familyRepresentation_continuous (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) :
    Continuous (familyRepresentation Γ E i p c) := by
  exact (LayerCoordinates.continuous_representation (Gal i.K) (E i p c)
    (hgroup := inferInstanceAs (IsTopologicalGroup
      (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
    (fun x => i.variety.point_stabilizer_isOpen x)).comp continuous_subtype_val

theorem familyRepresentation_apply (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) (n : ℕ) (hn : 0 < n) (z : Γ i)
    (x y : killedBy i.variety.Points p n) (h : z • (x : i.variety.Points) = (y : i.variety.Points)) :
    ((familyRepresentation Γ E i p c z).val.map (PadicInt.toZModPow n)).mulVec
      ((E i p c).coord n hn x) = (E i p c).coord n hn y :=
  LayerCoordinates.representation_apply (Gal i.K) (E i p c) n hn z.val x y h

end Q473.PrimeBridge
