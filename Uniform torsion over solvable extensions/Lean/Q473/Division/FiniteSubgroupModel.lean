import Q473.Division.FiniteSupport
import Q473.Division.FiniteEtale
import Q473.Division.FiniteEtaleOrder
import Q473.Division.ImmersionTest

/-! The reduced closed subscheme supported on a finite Galois-stable
subgroup of the geometric points of an abelian variety. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division
open ClosedField

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem finite_subgroup_model (W : AddSubgroup A.Points) (hf : (W : Set A.Points).Finite)
    (hs : ∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points)) :
    ∃ (Y : Over (Spec (.of K))) (j : Y ⟶ A.obj),
      IsFinite Y.hom ∧ Etale Y.hom ∧ IsClosedImmersion j.left ∧
      SubgroupImmersion (A := A) j ∧ finiteEtaleOrder Y = Nat.card W ∧
      ∀ x : A.Points, x ∈ W ↔ ∃ z : geometricSpec K ⟶ Y, ambient j z = x := by
  obtain ⟨Z,hZ,hfin,h⟩ := finite_stable_support A W hf hs
  obtain ⟨X,i,hi,hr,hred⟩ := reduced_closed Z hZ
  have : IsProper A.obj.hom := A.proper
  have : Finite Z := hfin.to_subtype
  have : Finite X := Finite.of_injective (fun x => (⟨i x,by rw [← hr]; exact ⟨x,rfl⟩⟩ : Z))
    (fun _ _ e => i.isClosedEmbedding.injective (congrArg Subtype.val e))
  let Y := Over.mk (i ≫ A.obj.hom)
  let j : Y ⟶ A.obj := Over.homMk i rfl
  have : IsClosedImmersion j.left := hi
  have : AlgebraicGeometry.IsReduced Y.left := hred
  have : Finite Y.left := inferInstanceAs (Finite X)
  have : IsProper Y.hom := by change IsProper (i ≫ A.obj.hom); infer_instance
  obtain ⟨hfi,het⟩ := finite_etale_of_finite_points Y.hom
  have hm (x : A.Points) : x ∈ W ↔ ∃ z : geometricSpec K ⟶ Y, ambient j z = x := by
    rw [← h x, ← hr]
    let p : geometricSpec K ⟶ A.obj := x
    constructor
    · intro hx
      have : AlgebraicGeometry.IsReduced (geometricSpec K).left := by
        change AlgebraicGeometry.IsReduced (Spec (.of (AlgebraicClosure K)))
        infer_instance
      have hsub : Set.range p.left ⊆ Set.range i := by
        rintro _ ⟨z,rfl⟩
        have he : z = IsLocalRing.closedPoint (AlgebraicClosure K) :=
          Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _
        exact (congrArg (fun a => p.left a ∈ Set.range i) he).mpr hx
      obtain ⟨u,hu⟩ := Q473.CountBridge.lift_through_closed i p.left hsub
      have hw : u ≫ Y.hom = (geometricSpec K).hom := by
        change u ≫ i ≫ A.obj.hom = _
        rw [← Category.assoc, hu, p.w]
      refine ⟨Over.homMk u hw, ?_⟩
      change Over.homMk u hw ≫ j = p
      ext1
      exact hu
    · rintro ⟨z,rfl⟩
      exact ⟨z.left (IsLocalRing.closedPoint (AlgebraicClosure K)),rfl⟩
  refine ⟨Y,j,hfi,het,hi,subgroupImmersion_of_points j W hm,?_,hm⟩
  let e : (geometricSpec K ⟶ Y) → W := fun z => ⟨ambient j z,(hm _).mpr ⟨z,rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · exact fun _ _ hz => ambient_injective j _ (congrArg Subtype.val hz)
    · intro x
      obtain ⟨z,hz⟩ := (hm _).mp x.property
      exact ⟨z,Subtype.ext hz⟩
  exact (finite_etale_order Y).symm.trans (Nat.card_congr (Equiv.ofBijective e he))

end Q473.Division
