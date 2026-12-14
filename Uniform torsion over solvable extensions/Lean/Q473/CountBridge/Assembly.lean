import Q473.CountBridge.Degrees
import Q473.CountBridge.Weil
import Q473.CountBridge.Density
import Q473.CountBridge.OpenPower
import Q473.CountBridge.Dominant

/-! # Uniformity for a represented Weil-restriction family -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473.Height

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k] {Y : Scheme.{u}}

structure PolynomialWeilFamily (y : Y ⟶ Spec (CommRingCat.of k)) (e : ℕ) where
  B : Scheme.{u}
  A : Scheme.{u}
  W : Scheme.{u}
  cover : A ⟶ B
  ground : B ⟶ Spec (CommRingCat.of k)
  family : W ⟶ B
  represent : WeilRepresentation cover ground y family
  specialize : ∀ f : Polynomial k, f.Monic → f.Separable → f.natDegree = e →
    ∃ b : Spec (CommRingCat.of k) ⟶ B, b ≫ ground = 𝟙 _ ∧
      ∃ ι : Spec (CommRingCat.of (AdjoinRoot f)) ≅ pullback b cover,
        ι.hom ≫ pullback.fst b cover = Spec.algebraMap k (AdjoinRoot f)

theorem PolynomialWeilFamily.bound {y : Y ⟶ Spec (CommRingCat.of k)} {e : ℕ}
    (P : PolynomialWeilFamily y e) (h : UniformFiberBound P.family P.ground) :
    ∃ C : ℕ, ∀ f : Polynomial k, f.Monic → f.Separable → f.natDegree = e →
      PointBound (FieldPoints y (AdjoinRoot f)) C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro f hm hs hd
  obtain ⟨b, hb, ι, hι⟩ := P.specialize f hm hs hd
  let E := weilRingFiberEquiv P.represent b ι (by rw [weilFiberStructure hb, hι])
  exact (hC b hb).of_injective E E.injective

theorem bounded_degree_of_weil_families [CharZero k]
    (y : Y ⟶ Spec (CommRingCat.of k)) (D : ℕ)
    (F : ∀ e : ℕ, 0 < e → e ≤ D → PolynomialWeilFamily y e)
    (h : ∀ e he hd, UniformFiberBound (F e he hd).family (F e he hd).ground) :
    ∃ C : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_polynomials y D fun e he hd => (F e he hd).bound (h e he hd)

/-- Nondensity is required only for the target of the specialized map. -/
theorem uniform_of_dominant_power {B X S T Z U : Scheme.{u}} [IsIntegral S]
    [Subsingleton S] [Subsingleton T] (x : X ⟶ B) [Smooth x] (β : B ⟶ S)
    (hbase : BaseBounds x β) (hslices : SliceBounds x β)
    (n : ℕ) (g : T ⟶ S) (z : Z ⟶ T)
    (i : U ⟶ pullback (base x n ≫ β) g) [IsOpenImmersion i]
    (p : U ⟶ Z) [IsDominant p]
    (hp : p ≫ z = i ≫ pullback.snd (base x n ≫ β) g)
    (htarget : ¬ Dense (sectionPoints z)) :
    UniformFiberBound x β := by
  refine uniform_of_nondense_power x β hbase hslices (forget_isOpenMap_of_smooth x)
    ⟨n, ?_⟩
  exact not_dense_of_base_change (base x n ≫ β) g
    (not_dense_of_dominant_open (pullback.snd (base x n ≫ β) g) z i p hp htarget)

end Q473.CountBridge
