import Q473.DepthBridge.ProductGeometry

/-! Positive powers from binary products, with all coordinate injections and
projections defined over the ground field. -/

noncomputable section
namespace Q473.DepthBridge
open Q473.Variety

variable {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ}

private def identityGroundMap (A : AbelianVariety K) : GroundMap A A where
  app T := AddMonoidHom.id (A.sections T)
  natural _ _ := rfl

private def firstPower (A : AbelianVariety K) : FinitePower A 1 where
  variety := A
  dim := (one_mul _).symm
  points := {
    toFun := fun x _ => x
    invFun := fun x => x 0
    left_inv := fun _ => rfl
    right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
    map_add' := fun _ _ => rfl }
  inc _ := identityGroundMap A
  proj _ := identityGroundMap A
  inc_apply j x := by
    funext i
    change x = (Pi.single j x : Fin 1 → A.Points) i
    rw [Subsingleton.elim i j, Pi.single_eq_same]
  proj_apply _ _ := rfl

private def prependPoint (M : Type) [AddCommGroup M] (r : ℕ) :
    (M × (Fin r → M)) ≃+ (Fin (r + 1) → M) where
  toEquiv := Fin.consEquiv (fun _ : Fin (r+1) => M)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [Fin.consEquiv]

private theorem productCoordinates (P : FinitePower A r) (z : A.Points × P.variety.Points) :
    ((AddEquiv.refl A.Points).prodCongr P.points) z = (z.1, P.points z.2) := rfl

private def nextPower (P : FinitePower A r) (D : BinaryProduct A P.variety) :
    FinitePower A (r+1) where
  variety := D.variety
  dim := by rw [D.dim, P.dim, Nat.succ_mul, Nat.add_comm]
  points := (D.points.trans ((AddEquiv.refl A.Points).prodCongr P.points)).trans
    (prependPoint A.Points r)
  inc := Fin.cons D.inl (fun j => D.inr.comp (P.inc j))
  proj := Fin.cons D.fst (fun j => (P.proj j).comp D.snd)
  inc_apply j x := by
    funext i
    cases j using Fin.cases <;> cases i using Fin.cases <;>
      simp [prependPoint, Fin.consEquiv, productCoordinates, GroundMap.comp_pts, D.inl_apply, D.inr_apply,
        P.inc_apply, Pi.single_apply]
  proj_apply i x := by
    cases i using Fin.cases <;>
      simp [prependPoint, Fin.consEquiv, productCoordinates, GroundMap.comp_pts, D.fst_apply, D.snd_apply,
        P.proj_apply]

/-- For a fixed A it suffices to know products with A as the first factor. -/
theorem finitePower_of_binary (A : AbelianVariety K)
    (prod : ∀ B : AbelianVariety K, Nonempty (BinaryProduct A B))
    (r : ℕ) (hr : 0 < r) : Nonempty (FinitePower A r) := by
  induction r with
  | zero => exact (Nat.lt_irrefl _ hr).elim
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · exact ⟨firstPower A⟩
    obtain ⟨P⟩ := ih hr'
    obtain ⟨D⟩ := prod P.variety
    exact ⟨nextPower P D⟩

theorem productGeometry_of_binary
    (base : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
      (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
        Nonempty (BaseChangePoints A F))
    (prod : ∀ {K : Type} [Field K] [NumberField K] (A B : AbelianVariety K),
      Nonempty (BinaryProduct A B)) : ProductGeometry where
  base := base
  power A := finitePower_of_binary A (prod A)
  prod := prod

end Q473.DepthBridge
