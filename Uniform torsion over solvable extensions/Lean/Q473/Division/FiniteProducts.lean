import Q473.DepthBridge.BinaryScheme
import Q473.Division.GeometricConnection
import Q473.Variety.CM

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.CountBridge
namespace Q473.Division

variable {k : Type} [Field k]

private def terminalSectionsEquiv {I : Type} [IsEmpty I] (A : I → AbelianVariety k)
    (T : Over (Spec (.of k))) :
    (T ⟶ CMBasePoint k) ≃ (∀ i, (A i).sections T) where
  toFun _ i := isEmptyElim i
  invFun _ := Over.homMk T.hom (Category.comp_id _)
  left_inv x := by
    ext1
    exact x.w.symm.trans (Category.comp_id _)
  right_inv _ := funext fun i => isEmptyElim i

private def HasSectionProduct (I : Type) (k : Type) [Field k] : Prop :=
  ∀ A : I → AbelianVariety k,
    ∃ P : AbelianVariety k, ∃ e : ∀ T, P.sections T ≃+ (∀ i, (A i).sections T),
      ∀ {S T} (v : S ⟶ T) (p : P.sections T) (i : I),
        e S (P.restrict v p) i = (A i).restrict v (e T p i)

private theorem empty_section_product {I : Type} [IsEmpty I] : HasSectionProduct I k := by
  intro A
  obtain ⟨d, hd⟩ := exists_scheme_dimension_bound (𝟙 (Spec (.of k)))
  obtain ⟨n, hn⟩ := scheme_dim_nat_of_bound (X := Spec (.of k)) (IsLocalRing.closedPoint k) hd
  let P : AbelianVariety k := {
    obj := CMBasePoint k
    smooth := show Smooth (𝟙 (Spec (.of k))) from inferInstance
    proper := show IsProper (𝟙 (Spec (.of k))) from inferInstance
    connected := geometrically_connected_of_section (𝟙 (Spec (.of k))) (𝟙 _) (Category.id_comp _)
    dim := n
    dim_eq := hn
    groupLaw := fun T => (terminalSectionsEquiv A T).addCommGroup
    natural := by
      intro S T v x y
      apply (terminalSectionsEquiv A S).injective
      funext i
      exact isEmptyElim i
  }
  exact ⟨P, fun T => (terminalSectionsEquiv A T).addEquiv, fun _ _ i => isEmptyElim i⟩

private theorem reindex_section_product {I J : Type} (u : I ≃ J)
    (h : HasSectionProduct I k) : HasSectionProduct J k := by
  intro A
  obtain ⟨P, e, he⟩ := h (fun i => A (u i))
  let r (T : Over (Spec (.of k))) :
      (∀ i, (A (u i)).sections T) ≃+ (∀ j, (A j).sections T) := {
    toEquiv := Equiv.piCongrLeft (fun j => (A j).sections T) u
    map_add' := by
      intro p q
      funext j
      obtain ⟨i, rfl⟩ := u.surjective j
      simp only [Pi.add_apply, Equiv.toFun_as_coe, Equiv.piCongrLeft_apply_apply]
  }
  have hr (T : Over (Spec (.of k))) (x : ∀ i, (A (u i)).sections T) (i : I) :
      r T x (u i) = x i := Equiv.piCongrLeft_apply_apply _ _ _ _
  refine ⟨P, fun T => (e T).trans (r T), ?_⟩
  intro S T v p j
  obtain ⟨i, rfl⟩ := u.surjective j
  simp only [AddEquiv.trans_apply, hr]
  exact he v p i

private theorem option_section_product {I : Type} (h : HasSectionProduct I k) :
    HasSectionProduct (Option I) k := by
  intro A
  obtain ⟨B, e, he⟩ := h (fun i => A (some i))
  obtain ⟨P, d, hd⟩ := product_exists (A none) B
  let r (T : Over (Spec (.of k))) :
      (∀ i, (A i).sections T) ≃+ ((A none).sections T × ∀ i, (A (some i)).sections T) := {
    toEquiv := Equiv.piOptionEquivProd (β := fun i => (A i).sections T)
    map_add' := fun _ _ => rfl
  }
  refine ⟨P, fun T => ((d T).trans ((AddEquiv.refl _).prodCongr (e T))).trans (r T).symm, ?_⟩
  intro S T v p i
  cases i with
  | none =>
    change (d S (P.restrict v p)).1 = (A none).restrict v (d T p).1
    rw [hd]
  | some i =>
    change e S (d S (P.restrict v p)).2 i = (A (some i)).restrict v (e T (d T p).2 i)
    rw [hd]
    exact he v (d T p).2 i

/-- A finite product of abelian varieties represents the pointwise product on every test scheme. -/
theorem finite_product_exists {I : Type} [Fintype I] (A : I → AbelianVariety k) :
    ∃ P : AbelianVariety k, ∃ e : ∀ T, P.sections T ≃+ (∀ i, (A i).sections T),
      ∀ {S T} (v : S ⟶ T) (p : P.sections T) (i : I),
        e S (P.restrict v p) i = (A i).restrict v (e T p i) :=
  (Finite.induction_empty_option (P := fun J => HasSectionProduct J k)
    (fun u h => reindex_section_product u h) empty_section_product
    (fun h => option_section_product h) I) A

end Q473.Division
