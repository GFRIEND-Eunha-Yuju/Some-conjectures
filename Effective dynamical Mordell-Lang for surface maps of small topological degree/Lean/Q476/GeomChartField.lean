import Mathlib
import Q476.GeomCoordinateDomain

/-!
# A coordinate algebra and its function field

The coordinate functions on an irreducible affine chart generate a domain.
Its fraction field preserves all polynomial identities on the chart and
has the same transcendence degree.
-/

namespace Q476.GeomChartField

open Algebra

variable {X K σ : Type*} [Field K] (x : σ → X → K)

noncomputable abbrev B := Algebra.adjoin K (Set.range x)

abbrev E := FractionRing (B x)

theorem domain [TopologicalSpace X] [Nonempty X]
    (hirr : IsPreirreducible (Set.univ : Set X))
    (hclosed : ∀ p : MvPolynomial σ K,
      IsClosed {z : X | MvPolynomial.eval (fun i => x i z) p = 0}) :
    IsDomain (B x) :=
  GeomCoordinateDomain.adjoin_isDomain x hirr hclosed

def coord (i : σ) : B x :=
  ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

@[simp] theorem coord_apply (i : σ) (z : X) : (coord x i).val z = x i z := rfl

theorem aeval_coord_apply (p : MvPolynomial σ K) (z : X) :
    (MvPolynomial.aeval (coord x) p).val z = MvPolynomial.eval (fun i => x i z) p := by
  have h : (MvPolynomial.aeval (coord x) p).val = MvPolynomial.aeval x p :=
    MvPolynomial.comp_aeval_apply (coord x) (B x).val p
  exact (congrFun h z).trans (GeomCoordinateDomain.aeval_apply x p z)

noncomputable def η : B x →ₐ[K] E x :=
  IsScalarTower.toAlgHom K (B x) (E x)

theorem η_injective : Function.Injective (η x) :=
  IsFractionRing.injective (B x) (E x)

theorem aeval_field_eq_zero_iff (p : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => η x (coord x i)) p = 0 ↔
      ∀ z, MvPolynomial.eval (fun i => x i z) p = 0 := by
  rw [← MvPolynomial.comp_aeval_apply (coord x) (η x) p, ← map_zero (η x),
    (η_injective x).eq_iff]
  constructor
  · intro h z
    exact (aeval_coord_apply x p z).symm.trans (congrArg (fun b : B x => b.val z) h)
  · intro h
    exact Subtype.ext (funext fun z => (aeval_coord_apply x p z).trans (h z))

theorem trdeg_fractionRing (F R : Type*) [Field F] [CommRing R] [IsDomain R] [Algebra F R] :
    Algebra.trdeg F (FractionRing R) = Algebra.trdeg F R := by
  have hbase : FaithfulSMul F R :=
    (faithfulSMul_iff_algebraMap_injective F R).mpr (algebraMap F R).injective
  have hfield : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing R)).mpr
      (IsFractionRing.injective R (FractionRing R))
  have : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
  have hzero : Algebra.trdeg R (FractionRing R) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq (A := FractionRing R) F R, hzero, add_zero]

theorem trdeg_eq [IsDomain (B x)] :
    Algebra.trdeg K (E x) = Algebra.trdeg K (B x) :=
  trdeg_fractionRing K (B x)

theorem trdeg_eq_two [IsDomain (B x)] (h : Algebra.trdeg K (B x) = 2) :
    Algebra.trdeg K (E x) = 2 :=
  (trdeg_eq x).trans h

end Q476.GeomChartField
