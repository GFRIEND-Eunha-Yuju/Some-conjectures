import Q473.DepthBridge.ProductGeometry
import Q473.CountBridge.FiniteDimension
import Q473.CountBridge.RankNat
import Q473.Variety.Exact

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.DepthBridge
open Q473.Variety Q473.CountBridge Q473.Main

variable {K : Type} [Field K] (A B : AbelianVariety K)

def productObject : Over (Spec (.of K)) :=
  Over.mk (pullback.fst A.obj.hom B.obj.hom ≫ A.obj.hom)

def productFirst : productObject A B ⟶ A.obj :=
  Over.homMk (pullback.fst _ _) rfl

def productSecond : productObject A B ⟶ B.obj :=
  Over.homMk (pullback.snd _ _) pullback.condition.symm

def productEquiv (T : Over (Spec (.of K))) :
    (T ⟶ productObject A B) ≃ (A.sections T × B.sections T) where
  toFun t := (t ≫ productFirst A B, t ≫ productSecond A B)
  invFun p := by
    let f : T ⟶ A.obj := p.1
    let g : T ⟶ B.obj := p.2
    exact Over.homMk (pullback.lift f.left g.left (f.w.trans g.w.symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ A.obj.hom = T.hom
      rw [pullback.lift_fst_assoc, f.w])
  left_inv t := by
    ext1
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  right_inv p := by
    apply Prod.ext
    · change (show T ⟶ A.obj from _) = (show T ⟶ A.obj from p.1)
      ext1
      exact pullback.lift_fst _ _ _
    · change (show T ⟶ B.obj from _) = (show T ⟶ B.obj from p.2)
      ext1
      exact pullback.lift_snd _ _ _

theorem productEquiv_natural {S T : Over (Spec (.of K))} (v : S ⟶ T)
    (x : T ⟶ productObject A B) :
    productEquiv A B S (v ≫ x) =
      (A.restrict v ((productEquiv A B T x).1), B.restrict v ((productEquiv A B T x).2)) :=
  Prod.ext (Category.assoc v x (productFirst A B)) (Category.assoc v x (productSecond A B))

theorem scheme_dim_nat_of_bound {X : Scheme.{0}} (x : X) {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) : ∃ n : ℕ, topologicalKrullDim X = n := by
  induction d with
  | zero =>
    refine ⟨0, le_antisymm hd ?_⟩
    simpa using dim_nonneg_of_point x
  | succ d ih =>
    rcases hd.eq_or_lt with h | h
    · exact ⟨_, h⟩
    · exact ih (dim_le_of_lt_succ h)

theorem product_exists :
    ∃ P : AbelianVariety K, ∃ e : ∀ T, P.sections T ≃+ (A.sections T × B.sections T),
      ∀ {S T} (v : S ⟶ T) (p : P.sections T),
        e S (P.restrict v p) = (A.restrict v (e T p).1, B.restrict v (e T p).2) := by
  let : Smooth A.obj.hom := A.smooth
  let : Smooth B.obj.hom := B.smooth
  let : IsProper A.obj.hom := A.proper
  let : IsProper B.obj.hom := B.proper
  let : GeometricallyConnected A.obj.hom := A.connected
  let : GeometricallyConnected B.obj.hom := B.connected
  let f := pullback.fst A.obj.hom B.obj.hom
  have hs : Smooth (productObject A B).hom := by
    change Smooth (f ≫ A.obj.hom)
    unfold f
    infer_instance
  have hp : IsProper (productObject A B).hom := by
    change IsProper (f ≫ A.obj.hom)
    unfold f
    infer_instance
  have hc : GeometricallyConnected (productObject A B).hom :=
    GeometricallyConnected.comp (pullback.fst A.obj.hom B.obj.hom) A.obj.hom
  obtain ⟨d, hd⟩ := exists_scheme_dimension_bound (productObject A B).hom
  let T₀ := Over.mk (𝟙 (Spec (.of K)))
  let o := (productEquiv A B T₀).symm (0, 0)
  let x : (productObject A B).left := o.left (show PrimeSpectrum K from ⟨⊥, inferInstance⟩)
  obtain ⟨n, hn⟩ := scheme_dim_nat_of_bound x hd
  let P : AbelianVariety K := {
    obj := productObject A B
    smooth := hs
    proper := hp
    connected := hc
    dim := n
    dim_eq := hn
    groupLaw := fun T => (productEquiv A B T).addCommGroup
    natural := by
      intro S T v x y
      let := (productEquiv A B T).addCommGroup
      let := (productEquiv A B S).addCommGroup
      apply (productEquiv A B S).injective
      have add (R : Over (Spec (.of K))) (a b : R ⟶ productObject A B) :
          let := (productEquiv A B R).addCommGroup
          productEquiv A B R (a+b) = productEquiv A B R a + productEquiv A B R b :=
        by
          let := (productEquiv A B R).addCommGroup
          exact (productEquiv A B R).addEquiv.map_add a b
      rw [add, productEquiv_natural, add, productEquiv_natural, productEquiv_natural]
      simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  }
  exact ⟨P, fun T => (productEquiv A B T).addEquiv,
    fun v p => productEquiv_natural A B v p⟩

end Q473.DepthBridge
