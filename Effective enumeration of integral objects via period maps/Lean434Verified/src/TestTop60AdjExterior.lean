import TestTop60AdjGlue

/-! Normalized closed adjunction on actual exterior powers, including the
formula on simple tensors, and a finite-subset interface for intersections. -/
noncomputable section
namespace Q478.Top60.Adj
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6000

variable {X Z S : Scheme.{0}} (π : X ⟶ S) (i : Z ⟶ X)
    {ι I : Type} {D : ι → X.IdealSheafData} {j : I → ι} {d n : ℕ}
    {L : X.Line} {a : X.Raw}

abbrev exterior (d : ℕ) := (fam π).diff.omega.exterior d

/-- Transport in the source of an actual tensor pullback. -/
def pull_equiv {M N : ModSh.{0,0,0} X.𝒪} (e : M.Equiv N) :
    (i.map𝒪.pullMod M).Equiv (i.map𝒪.pullMod N) :=
  (i.map𝒪.isBC_unitMod M).liftEquiv (((i.map𝒪.unitMod N).precomp_isBC_iff e.toHom
    (fun z ↦ (e (i z)).bijective)).mpr (i.map𝒪.isBC_unitMod N))

lemma pull_equiv_unit {M N : ModSh.{0,0,0} X.𝒪} (e : M.Equiv N) (z : Z) (v : M (i z)) :
    pull_equiv i e z (i.map𝒪.unitMod M z v) = i.map𝒪.unitMod N z (e (i z) v) :=
  (i.map𝒪.isBC_unitMod M).liftEquiv_apply _ z v

variable [IsClosedImmersion i]

/-- Normalized formula on all simple wedge tensors. This is an equality
*in the exterior module on Z*, not just after evaluating at closed points. -/
theorem exterior_formula [Fintype I] (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    (hd : ∀ z, π.rdim (i z) = d) (e : (I ⊕ Fin n) ≃ Fin d)
    (ha : L.Reg a) (he : ∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x}) :
    ∃ F : (i.map𝒪.pullMod ((exterior π d).twist L)).Equiv (exterior (i ≫ π) n),
      ∀ (z : Z) (t : I → X.Os (i z)), (∀ k, (D (j k)).stalk (i z) = Ideal.span {t k}) →
      ∀ r, r * ∏ k, t k = a (i z) → ∀ y : Fin n → X.Os (i z),
      let U := (fam π).diff.stalk (i z)
      let V := (fam (i ≫ π)).diff.stalk z
      F z (i.map𝒪.unitMod ((exterior π d).twist L) z
        (r • Wedge.wedge (X.Os (i z)) d (Sum.elim (U.dx ∘ t) (U.dx ∘ y) ∘ e.symm))) =
        Wedge.wedge (Z.Os z) n (V.dx ∘ i.mapOs z ∘ y) := by
  obtain ⟨R,⟨bc,hR⟩,_⟩ := adjunction_map π i h hj hk hd e ha he
  let A := ((fam π).diff.exteriorPiece d).twist L
  let B := (fam (i ≫ π)).diff.exteriorPiece n
  let G := (i.map𝒪.isBC_unitMod _).liftEquiv bc
  refine ⟨(pull_equiv i A).trans (G.trans B.symm), ?_⟩
  intro z t ht r hr y U V
  let v := Wedge.wedge (X.Os (i z)) d (Sum.elim (U.dx ∘ t) (U.dx ∘ y) ∘ e.symm)
  let w := Wedge.wedge (Z.Os z) n (V.dx ∘ i.mapOs z ∘ y)
  change (B z).symm (G z (pull_equiv i A z (i.map𝒪.unitMod _ z (r • v)))) = w
  rw [pull_equiv_unit, LinearEquiv.symm_apply_eq]
  refine ((i.map𝒪.isBC_unitMod _).liftEquiv_apply bc z (A (i z) (r • v))).trans ?_
  have eq : A (i z) (r • v) = r • symbol U e t y :=
    map_smul (A (i z)) (r : X.𝒪 (i z)) v
  exact (congrArg (R z) eq).trans (hR z t ht r hr y)

/-- The subset need not exhaust the labels through the point. There is no
assumption on the dimension, projectivity, or irreducibility of Z. -/
theorem exterior_finset (h : π.SNC D) (w : Finset ι)
    (hk : i.ker = ⨆ k : ↥w, D k.val) (hd : ∀ z, π.rdim (i z) = d) (ha : L.Reg a)
    (he : ∀ x, (∏ k : ↥w, D k.val).stalk x = Ideal.span {a x}) :
    Nonempty ((i.map𝒪.pullMod ((exterior π d).twist L)).Equiv (exterior (i ≫ π) (d - w.card))) := by
  have H := adjunction π i h (j := (Subtype.val : ↥w → ι)) Subtype.val_injective hk hd ha he
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at H
  obtain ⟨F⟩ := H
  exact ⟨(pull_equiv i (((fam π).diff.exteriorPiece d).twist L)).trans
    (F.trans ((fam (i ≫ π)).diff.exteriorPiece _).symm)⟩

end Q478.Top60.Adj
