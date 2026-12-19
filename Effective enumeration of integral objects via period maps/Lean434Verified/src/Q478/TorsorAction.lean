import Q478.DyadicTorsor

/-!
# Coordinate-ring actions of μ₂ in Example 5.2

The universal point of `Spec A × μ₂` recovers an actual tensor-valued coaction
from an arbitrary affine torsor. Simple transitivity gives an inverse to the
canonical map on coordinate rings, without a choice of Kummer generator.
Conversely a faithfully flat principal coaction recovers the point functor.
`ringClassesEquiv` identifies the quotient for the ring formulation with the
previous rational quotient. `principal_spec` gives the principal isomorphism
on fibre products of schemes.
-/

namespace Q478.Twelve.MuTwoAction

noncomputable section

open QuadraticAlgebra
open scoped TensorProduct

universe u

variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T]

/-- Coordinate algebra of the group scheme μ₂. -/
abbrev H (R : Type u) [CommRing R] := KummerAlg (1 : R)

/-- The first projection on rings. -/
abbrev first (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    A →ₐ[R] A ⊗[R] H R := Algebra.TensorProduct.includeLeft

/-- Universal μ₂ coordinate on the product. -/
def coord (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : A ⊗[R] H R :=
  1 ⊗ₜ[R] ω

theorem coord_sq (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    coord R A ^ 2 = 1 := by
  change KummerCover.root A (1 : R) ^ 2 = 1
  rw [KummerCover.root_sq, map_one]

/-- Pair a point of `Spec A` with a point of μ₂. -/
def pair (f : A →ₐ[R] T) (u : T) (hu : u ^ 2 = 1) : A ⊗[R] H R →ₐ[R] T :=
  Algebra.TensorProduct.lift f (QuadraticAlgebra.lift ⟨u, by simp [← sq, hu]⟩)
    (fun _ _ ↦ Commute.all _ _)

theorem pair_first (f : A →ₐ[R] T) (u : T) (hu : u ^ 2 = 1) :
    (pair f u hu).comp (first R A) = f := by
  simp only [pair, first, Algebra.TensorProduct.lift_comp_includeLeft]

theorem pair_coord (f : A →ₐ[R] T) (u : T) (hu : u ^ 2 = 1) :
    pair f u hu (coord R A) = u := by
  simp [pair, coord]

theorem product_ext {f g : A ⊗[R] H R →ₐ[R] T}
    (h : f.comp (first R A) = g.comp (first R A)) (k : f (coord R A) = g (coord R A)) :
    f = g := by
  apply Algebra.TensorProduct.ext h
  exact QuadraticAlgebra.algHom_ext k

/-- The action in coordinates, evaluated at the two universal points. -/
def coaction (P : AffineMuTwoTorsor R A) : A →ₐ[R] A ⊗[R] H R :=
  P.act (coord R A) (coord_sq R A) (first R A)

theorem evaluate (P : AffineMuTwoTorsor R A) (f : A →ₐ[R] T) (u : T) (hu : u ^ 2 = 1) :
    (pair f u hu).comp (coaction P) = P.act u hu f := by
  unfold coaction
  simp only [P.natural, pair_coord, pair_first]

/-- The counit is substitution of `1` for the universal root of unity. -/
theorem counit (P : AffineMuTwoTorsor R A) :
    (pair (AlgHom.id R A) 1 (one_pow 2)).comp (coaction P) = AlgHom.id R A := by
  rw [evaluate, P.one]

/-- On `(A ⊗ H) ⊗ H` this realizes `id ⊗ Δ` with `Δ(u) = u ⊗ u`. -/
def duplicate (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    A ⊗[R] H R →ₐ[R] (A ⊗[R] H R) ⊗[R] H R :=
  pair ((first R _).comp (first R A))
    (coord R (A ⊗[R] H R) * first R _ (coord R A))
    (by rw [mul_pow, coord_sq, ← map_pow, coord_sq, map_one, one_mul])

/-- Tensor an algebra morphism with the identity on the group. -/
def push (f : A →ₐ[R] B) : A ⊗[R] H R →ₐ[R] B ⊗[R] H R :=
  Algebra.TensorProduct.map f (AlgHom.id R (H R))

theorem push_first (f : A →ₐ[R] B) :
    (push f).comp (first R A) = (first R B).comp f := by
  exact Algebra.TensorProduct.map_comp_includeLeft _ _

theorem push_coord (f : A →ₐ[R] B) : push f (coord R A) = coord R B := by
  simp only [push, coord, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

theorem push_coaction (P : AffineMuTwoTorsor R A) (f : A →ₐ[R] B) :
    (push f).comp (coaction P) = P.act (coord R B) (coord_sq R B) ((first R B).comp f) := by
  unfold coaction
  simp only [P.natural, push_first, push_coord]

/-- Coassociativity in the common left-associated tensor product. -/
theorem coassoc (P : AffineMuTwoTorsor R A) :
    (push (coaction P)).comp (coaction P) = (duplicate R A).comp (coaction P) := by
  rw [push_coaction, duplicate]
  refine Eq.trans ?_ (evaluate P _ _ _).symm
  unfold coaction
  simp only [P.natural]
  exact (P.mul _ _ (coord_sq R _) (by rw [← map_pow, coord_sq, map_one]) _).symm

/-- The canonical map dual to `(x,u) ↦ (x,ux)`. -/
def canonical (ρ : A →ₐ[R] A ⊗[R] H R) : A ⊗[R] A →ₐ[R] A ⊗[R] H R :=
  Algebra.TensorProduct.lift (first R A) ρ (fun _ _ ↦ Commute.all _ _)

theorem canonical_left (ρ : A →ₐ[R] A ⊗[R] H R) :
    (canonical ρ).comp Algebra.TensorProduct.includeLeft = first R A := by
  simp only [canonical, Algebra.TensorProduct.lift_comp_includeLeft]

theorem canonical_right (ρ : A →ₐ[R] A ⊗[R] H R) :
    (canonical ρ).comp Algebra.TensorProduct.includeRight = ρ := by
  simp only [canonical, Algebra.TensorProduct.lift_comp_includeRight']

/-- A division morphism is obtained from the two universal points on `P × P`.
Uniqueness for the universal pair on `P × μ₂` proves the other inverse law. -/
theorem canonical_bijective (P : AffineMuTwoTorsor R A) :
    Function.Bijective (canonical (coaction P)) := by
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  let c := canonical (coaction P)
  have hl : c.comp l = first R A := canonical_left _
  have hr : c.comp r = coaction P := canonical_right _
  obtain ⟨u, ⟨hu, he⟩, _⟩ := P.principal l r
  let d := pair l u hu
  have hd : d.comp (first R A) = l := pair_first _ _ _
  have hc : d.comp (coaction P) = r := (evaluate P _ _ _).trans he
  have hdc : d.comp c = AlgHom.id R (A ⊗[R] A) := by
    apply Algebra.TensorProduct.ext
    · change d.comp (c.comp l) = l
      rw [hl, hd]
    · change d.comp (c.comp r) = r
      rw [hr, hc]
  have hcd : c.comp d = AlgHom.id R (A ⊗[R] H R) := by
    apply product_ext
    · change c.comp (d.comp (first R A)) = first R A
      rw [hd, hl]
    · change c (pair l u hu (coord R A)) = coord R A
      rw [pair_coord]
      apply (P.principal (first R A) (coaction P)).unique
      · refine ⟨by rw [← map_pow, hu, map_one], ?_⟩
        have h := P.natural c u hu l
        rw [he, hl, hr] at h
        exact h.symm
      · exact ⟨coord_sq R A, rfl⟩
  exact ⟨(show Function.LeftInverse d c from fun x ↦ DFunLike.congr_fun hdc x).injective,
    (show Function.RightInverse d c from fun x ↦ DFunLike.congr_fun hcd x).surjective⟩

/-- The principal isomorphism of coordinate rings over an arbitrary base. -/
def principalIso (P : AffineMuTwoTorsor R A) : A ⊗[R] A ≃ₐ[R] A ⊗[R] H R :=
  AlgEquiv.ofBijective _ (canonical_bijective P)

/-- A single coordinate-ring square expresses equivariance of a morphism. -/
def Intertwines (ρ : A →ₐ[R] A ⊗[R] H R) (σ : B →ₐ[R] B ⊗[R] H R)
    (f : A →ₐ[R] B) : Prop := (push f).comp ρ = σ.comp f

theorem pair_push (g : B →ₐ[R] T) (u : T) (hu : u ^ 2 = 1) (f : A →ₐ[R] B) :
    (pair g u hu).comp (push f) = pair (g.comp f) u hu := by
  apply product_ext
  · rw [pair_first]
    change (pair g u hu).comp ((push f).comp (first R A)) = _
    rw [push_first, ← AlgHom.comp_assoc, pair_first]
  · rw [AlgHom.comp_apply, push_coord, pair_coord, pair_coord]

theorem intertwines_iff (P : AffineMuTwoTorsor R A) (Q : AffineMuTwoTorsor R B)
    (f : A →ₐ[R] B) : Intertwines (coaction P) (coaction Q) f ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T] (u : T) (hu : u ^ 2 = 1) (g : B →ₐ[R] T),
        (Q.act u hu g).comp f = P.act u hu (g.comp f) := by
  unfold Intertwines
  constructor
  · intro h T _ _ u hu g
    have he := congrArg (fun k : A →ₐ[R] B ⊗[R] H R ↦ (pair g u hu).comp k) h
    rw [← AlgHom.comp_assoc, pair_push, evaluate, ← AlgHom.comp_assoc, evaluate] at he
    exact he.symm
  · intro h
    rw [push_coaction]
    exact (h _ _ (coord_sq R B) (first R B)).symm

/-- Equivariant isomorphism expressed entirely on coordinate rings. -/
def Isomorphic (ρ : A →ₐ[R] A ⊗[R] H R) (σ : B →ₐ[R] B ⊗[R] H R) : Prop :=
  ∃ e : A ≃ₐ[R] B, Intertwines ρ σ e.toAlgHom

theorem isomorphic_iff (P : AffineMuTwoTorsor R A) (Q : AffineMuTwoTorsor R B) :
    Isomorphic (coaction P) (coaction Q) ↔ P.EquivIso Q :=
  exists_congr fun e ↦ intertwines_iff P Q e.toAlgHom

/-- Identify the universal coaction on the Kummer models. -/
theorem kummer_coaction {a : R} (ha : IsUnit a) :
    coaction (kummerTorsor ha) ω = (ω : KummerAlg a) ⊗ₜ[R] (ω : H R) := by
  change muTwoAct (coord R _) (coord_sq R _) (first R (KummerAlg a)) ω = _
  rw [muTwoAct_omega]
  simp [coord, first, Algebra.TensorProduct.tmul_mul_tmul]

/-- The new relation detects equality in the existing quotient. -/
theorem class_eq_iff (X Y : EligibleAffinePair) :
    affineClassOf X = affineClassOf Y ↔ X.val.point = Y.val.point ∧
      Isomorphic (coaction X.val.torsor) (coaction Y.val.torsor) := by
  rw [isomorphic_iff, affineClassOf_eq_iff]
  rfl

theorem eligible_iff (X : RationalAffinePair) :
    X.Eligible ↔ ∃! p : AffineEntry, (listedAffinePair p).val.point = X.point ∧
      Isomorphic (coaction (listedAffinePair p).val.torsor) (coaction X.torsor) := by
  simp only [isomorphic_iff]
  exact X.eligible_iff

/-! ## Reconstruction from a tensor-valued coaction -/

/-- Coordinate-ring conditions for a μ₂-torsor. No point action is part of this data. -/
structure IsTorsor (ρ : A →ₐ[R] A ⊗[R] H R) : Prop where
  flat : Module.FaithfullyFlat R A
  unit : (pair (AlgHom.id R A) 1 (one_pow 2)).comp ρ = AlgHom.id R A
  assoc : (push ρ).comp ρ = (duplicate R A).comp ρ
  principal : Function.Bijective (canonical ρ)

theorem isTorsor (P : AffineMuTwoTorsor R A) : IsTorsor (coaction P) :=
  ⟨P.flat, counit P, coassoc P, canonical_bijective P⟩

theorem comp_pair (g : B →ₐ[R] T) (f : A →ₐ[R] B) (u : B) (hu : u ^ 2 = 1) :
    g.comp (pair f u hu) = pair (g.comp f) (g u) (by rw [← map_pow, hu, map_one]) := by
  apply product_ext
  · rw [AlgHom.comp_assoc, pair_first, pair_first]
  · rw [AlgHom.comp_apply, pair_coord, pair_coord]

theorem pair_duplicate (f : A →ₐ[R] T) (u v : T) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
    (pair (pair f v hv) u hu).comp (duplicate R A) =
      pair f (u * v) (by rw [mul_pow, hu, hv, one_mul]) := by
  unfold duplicate
  rw [comp_pair]
  have h (x : A ⊗[R] H R) : pair (pair f v hv) u hu (first R _ x) = pair f v hv x :=
    DFunLike.congr_fun (pair_first (pair f v hv) u hu) x
  simp only [← AlgHom.comp_assoc, pair_first, map_mul, pair_coord, h]

variable {ρ : A →ₐ[R] A ⊗[R] H R}

/-- The inverse of the canonical map supplies the unique group element comparing two
points. This also works when `2` is not invertible. -/
theorem IsTorsor.simply_transitive (h : IsTorsor ρ) (f g : A →ₐ[R] T) :
    ∃! u : T, ∃ hu : u ^ 2 = 1, (pair f u hu).comp ρ = g := by
  let e := AlgEquiv.ofBijective (canonical ρ) h.principal
  let k := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  let d := k.comp e.symm.toAlgHom
  have de : d.comp (canonical ρ) = k := by
    apply AlgHom.ext
    intro x
    change k (e.symm (e x)) = k x
    rw [AlgEquiv.symm_apply_apply]
  have df : d.comp (first R A) = f := by
    rw [← canonical_left ρ, ← AlgHom.comp_assoc, de]
    exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have dg : d.comp ρ = g := by
    calc
      _ = (d.comp (canonical ρ)).comp Algebra.TensorProduct.includeRight := by
        exact congrArg (fun a : A →ₐ[R] A ⊗[R] H R ↦ d.comp a) (canonical_right ρ).symm
      _ = g := by rw [de]; exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have hu : d (coord R A) ^ 2 = 1 := by rw [← map_pow, coord_sq, map_one]
  have hd : pair f _ hu = d := product_ext ((pair_first _ _ _).trans df.symm) (pair_coord _ _ _)
  refine ⟨_, ⟨hu, by rw [hd, dg]⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  have he : (pair f v hv).comp (canonical ρ) = d.comp (canonical ρ) := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, canonical_left, pair_first, df]
    · change (pair f v hv).comp ((canonical ρ).comp Algebra.TensorProduct.includeRight) =
        d.comp ((canonical ρ).comp Algebra.TensorProduct.includeRight)
      rw [canonical_right, hv', dg]
  obtain ⟨x, hx⟩ := h.principal.surjective (coord R A)
  have hx' := DFunLike.congr_fun he x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hx, pair_coord] at hx'
  exact hx'

/-- Reconstruct the point functor from the ring data. -/
def ofCoaction (h : IsTorsor ρ) : AffineMuTwoTorsor R A where
  flat := h.flat
  act u hu f := (pair f u hu).comp ρ
  one := by
    intro T _ _ f
    have k := congrArg (fun a : A →ₐ[R] A ↦ f.comp a) h.unit
    rw [← AlgHom.comp_assoc, comp_pair] at k
    simpa only [map_one, AlgHom.comp_id] using k
  mul := by
    intro T _ _ u v hu hv f
    have k := congrArg (fun a : A →ₐ[R] (A ⊗[R] H R) ⊗[R] H R ↦
      (pair (pair f v hv) u hu).comp a) h.assoc
    rw [← AlgHom.comp_assoc, pair_push, ← AlgHom.comp_assoc, pair_duplicate] at k
    exact k.symm
  natural := by
    intro S T _ _ _ _ g u hu f
    rw [← AlgHom.comp_assoc, comp_pair]
  principal := h.simply_transitive

theorem coaction_ofCoaction (h : IsTorsor ρ) : coaction (ofCoaction h) = ρ := by
  have he : pair (first R A) _ (coord_sq R A) = AlgHom.id R (A ⊗[R] H R) :=
    product_ext (pair_first _ _ _) (pair_coord _ _ _)
  change (pair (first R A) _ (coord_sq R A)).comp ρ = ρ
  rw [he, AlgHom.id_comp]

theorem coaction_injective : Function.Injective (coaction (R := R) (A := A)) := by
  intro P Q h
  have k : @P.act = @Q.act := by
    funext T _ _ u hu f
    rw [← evaluate, h, evaluate]
  cases P
  cases Q
  cases k
  rfl

/-- On each algebra, the two definitions of a μ₂-torsor are equivalent. -/
def coactionEquiv (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    AffineMuTwoTorsor R A ≃ {ρ : A →ₐ[R] A ⊗[R] H R // IsTorsor ρ} where
  toFun P := ⟨coaction P, isTorsor P⟩
  invFun ρ := ofCoaction ρ.property
  left_inv P := coaction_injective (coaction_ofCoaction (isTorsor P))
  right_inv σ := Subtype.ext (coaction_ofCoaction σ.property)

/-! ## The quotient of rational coactions -/

/-- A rational chart point and a faithfully flat algebra with a principal coaction. -/
structure RingPair where
  point : RationalLegendrePoint
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  rho : A →ₐ[ℚ] A ⊗[ℚ] H ℚ
  torsor : IsTorsor rho

attribute [instance] RingPair.ring RingPair.alg

/-- Evaluate the coaction on points, retaining the underlying rational algebra. -/
def toAffine (X : RingPair) : RationalAffinePair where
  point := X.point
  A := X.A
  torsor := ofCoaction X.torsor

def fromAffine (X : RationalAffinePair) : RingPair where
  point := X.point
  A := X.A
  rho := coaction X.torsor
  torsor := isTorsor X.torsor

theorem toAffine_fromAffine (X : RationalAffinePair) : toAffine (fromAffine X) = X := by
  have h := (coactionEquiv ℚ X.A).left_inv X.torsor
  change ofCoaction (isTorsor X.torsor) = X.torsor at h
  exact congrArg (fun P : AffineMuTwoTorsor ℚ X.A ↦
    ({ point := X.point, A := X.A, torsor := P } : RationalAffinePair)) h

theorem fromAffine_toAffine (X : RingPair) : fromAffine (toAffine X) = X := by
  have h := (coactionEquiv ℚ X.A).right_inv ⟨X.rho, X.torsor⟩
  exact congrArg (fun P : {σ : X.A →ₐ[ℚ] X.A ⊗[ℚ] H ℚ // IsTorsor σ} ↦
    ({ point := X.point, A := X.A, rho := P.val, torsor := P.property } : RingPair)) h

/-- A model of the coaction may live on any dyadic algebra. Extension is tested by
restriction of points over all rational algebras, as in `IsScalarExtension`. -/
def RingPair.Eligible (X : RingPair) : Prop :=
  let dyadicAlg : Algebra DyadicInt X.A := Algebra.compHom X.A (algebraMap DyadicInt ℚ)
  let tower : IsScalarTower DyadicInt ℚ X.A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  X.point.Extends ∧ ∃ (B : Type) (_ : CommRing B) (_ : Algebra DyadicInt B)
    (σ : B →ₐ[DyadicInt] B ⊗[DyadicInt] H DyadicInt) (h : IsTorsor σ),
      @AffineMuTwoTorsor.IsScalarExtension DyadicInt ℚ X.A B _ _ _ _ _ _ X.alg dyadicAlg tower
        (ofCoaction h) (ofCoaction X.torsor)

theorem RingPair.eligible_iff (X : RingPair) : X.Eligible ↔ (toAffine X).Eligible := by
  let dyadicAlg : Algebra DyadicInt X.A := Algebra.compHom X.A (algebraMap DyadicInt ℚ)
  let tower : IsScalarTower DyadicInt ℚ X.A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  constructor
  · rintro ⟨ht, B, _, _, σ, h, he⟩
    exact ⟨ht, B, inferInstance, inferInstance, ofCoaction h, he⟩
  · rintro ⟨ht, B, _, _, P, he⟩
    refine ⟨ht, B, inferInstance, inferInstance, coaction P, isTorsor P, ?_⟩
    have h : ofCoaction (isTorsor P) = P := (coactionEquiv DyadicInt B).left_inv P
    rw [h]
    exact he

/-- The relation on pairs uses only equality of chart points and one tensor square. -/
def RingPair.IsIso (X Y : RingPair) : Prop := X.point = Y.point ∧ Isomorphic X.rho Y.rho

theorem RingPair.isIso_iff (X Y : RingPair) :
    X.IsIso Y ↔ (toAffine X).IsIso (toAffine Y) := by
  have h := isomorphic_iff (ofCoaction X.torsor) (ofCoaction Y.torsor)
  rw [coaction_ofCoaction, coaction_ofCoaction] at h
  exact and_congr Iff.rfl h

abbrev EligibleRingPair := {X : RingPair // X.Eligible}

def eligibleEquiv : EligibleRingPair ≃ EligibleAffinePair where
  toFun X := ⟨toAffine X, X.val.eligible_iff.mp X.property⟩
  invFun X := ⟨fromAffine X, (fromAffine X).eligible_iff.mpr (by
    rw [toAffine_fromAffine]; exact X.property)⟩
  left_inv X := Subtype.ext (fromAffine_toAffine X)
  right_inv X := Subtype.ext (toAffine_fromAffine X)

def ringSetoid : Setoid EligibleRingPair where
  r X Y := X.val.IsIso Y.val
  iseqv := by
    have h := RationalAffinePair.isIso_equivalence
    exact ⟨fun X ↦ (X.val.isIso_iff X.val).mpr (h.refl _),
      fun {X Y} k ↦ (Y.val.isIso_iff X.val).mpr (h.symm ((X.val.isIso_iff Y.val).mp k)),
      fun {X Y Z} k l ↦ (X.val.isIso_iff Z.val).mpr
        (h.trans ((X.val.isIso_iff Y.val).mp k) ((Y.val.isIso_iff Z.val).mp l))⟩

/-- Eligible coactions modulo actual equivariant rational algebra isomorphisms. -/
abbrev RingClasses := Quotient ringSetoid

def ringClassesEquiv : RingClasses ≃ AffineClasses :=
  Quotient.congr eligibleEquiv (fun X Y ↦ X.val.isIso_iff Y.val)

/-- Each entry is sent to its Kummer coaction on the actual quadratic algebra. -/
def listedRingPair (p : AffineEntry) : EligibleRingPair :=
  eligibleEquiv.symm (listedAffinePair p)

def listedRingClass (p : AffineEntry) : RingClasses := Quotient.mk ringSetoid (listedRingPair p)

theorem listedRingClass_bijective : Function.Bijective listedRingClass := by
  change Function.Bijective (fun p ↦ ringClassesEquiv.symm (listedAffineClass p))
  exact ringClassesEquiv.symm.bijective.comp listedAffineClass_bijective

def ringEnumeration : AffineEntry ≃ RingClasses :=
  Equiv.ofBijective listedRingClass listedRingClass_bijective

theorem ringClasses_card : Nat.card RingClasses = 12 :=
  (Nat.card_congr ringClassesEquiv).trans affineClasses_card

theorem ring_exactly_once (X : RingPair) : X.Eligible ↔
    ∃! p : AffineEntry, (listedRingPair p).val.IsIso X := by
  rw [X.eligible_iff, RationalAffinePair.eligible_iff]
  apply existsUnique_congr
  intro p
  rw [RingPair.isIso_iff]
  change _ ↔ (toAffine (fromAffine (listedAffinePair p).val)).IsIso (toAffine X)
  rw [toAffine_fromAffine]

/-- Classification in the coordinate-ring formulation of Example 5.2. -/
theorem twelve_coactions :
    Nat.card RingClasses = 12 ∧ Function.Bijective listedRingClass ∧
      ∀ X : RingPair, X.Eligible ↔ ∃! p : AffineEntry, (listedRingPair p).val.IsIso X :=
  ⟨ringClasses_card, listedRingClass_bijective, ring_exactly_once⟩

/-! ## Comparison with morphisms of affine schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open KummerCover

/-- The principal map respects the algebra structure from the first factor. -/
def canonicalOver (ρ : A →ₐ[R] A ⊗[R] H R) : A ⊗[R] A →ₐ[A] A ⊗[R] H R :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) ρ (fun _ _ ↦ Commute.all _ _)

theorem canonicalOver_eq (ρ : A →ₐ[R] A ⊗[R] H R) :
    (canonicalOver ρ).restrictScalars R = canonical ρ := by
  apply Algebra.TensorProduct.ext'
  intro x y
  rfl

def principalOver (h : IsTorsor ρ) : A ⊗[R] A ≃ₐ[A] A ⊗[R] H R :=
  AlgEquiv.ofBijective (canonicalOver ρ) (by
    change Function.Bijective ((canonicalOver ρ).restrictScalars R)
    rw [canonicalOver_eq]
    exact h.principal)

/-- The scheme morphism dual to a tensor coaction. -/
def schemeAction (ρ : A →ₐ[R] A ⊗[R] H R) :
    pullback (projection R A) (projection R (H R)) ⟶ Spec (.of A) :=
  (pullbackSpecIso R A (H R)).hom ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom)

theorem kummer_schemeAction {a : R} (ha : IsUnit a) :
    schemeAction (coaction (kummerTorsor ha)) = KummerCover.action a := rfl

/-- For every principal coaction the scheme map `(x,u) ↦ (x,ux)` is an isomorphism. -/
theorem principal_spec (h : IsTorsor ρ) :
    ∃ e : pullback (projection R A) (projection R (H R)) ≅
        pullback (projection R A) (projection R A),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      e.hom ≫ pullback.snd _ _ = schemeAction ρ := by
  have he : (principalOver h).toAlgHom.restrictScalars R = canonical ρ := canonicalOver_eq _
  refine ⟨pullbackIso (principalOver h), pullbackIso_fst _, ?_⟩
  rw [pullbackIso_snd, he, canonical_right]
  rfl

/-- The product of the induced morphism of spectra with the identity of μ₂. -/
def schemePush (f : A →ₐ[R] B) :
    pullback (projection R B) (projection R (H R)) ⟶
      pullback (projection R A) (projection R (H R)) :=
  (pullbackSpecIso R B (H R)).hom ≫ Spec.map (CommRingCat.ofHom (push f).toRingHom) ≫
    (pullbackSpecIso R A (H R)).inv

/-- Equivariance can be checked on the diagram of actual scheme morphisms. -/
theorem scheme_intertwines_iff (ρ : A →ₐ[R] A ⊗[R] H R) (σ : B →ₐ[R] B ⊗[R] H R)
    (f : A →ₐ[R] B) :
    schemePush f ≫ schemeAction ρ = schemeAction σ ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ↔
      Intertwines ρ σ f := by
  simp only [schemePush, schemeAction, Category.assoc, Iso.inv_hom_id_assoc]
  rw [cancel_epi, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  change CommRingCat.ofHom (((push f).comp ρ).toRingHom) =
    CommRingCat.ofHom ((σ.comp f).toRingHom) ↔ _
  constructor
  · intro h
    exact AlgHom.ext fun x ↦ congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of (B ⊗[R] H R) ↦
      g x) h
  · intro h
    unfold Intertwines at h
    rw [h]

/-- Equivariant algebra isomorphisms tested by the square of scheme morphisms. -/
def RingPair.SchemeIso (X Y : RingPair) : Prop := X.point = Y.point ∧
  ∃ e : X.A ≃ₐ[ℚ] Y.A, schemePush e.toAlgHom ≫ schemeAction X.rho =
    schemeAction Y.rho ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)

theorem RingPair.schemeIso_iff (X Y : RingPair) : X.SchemeIso Y ↔ X.IsIso Y :=
  and_congr Iff.rfl (exists_congr fun e ↦ scheme_intertwines_iff X.rho Y.rho e.toAlgHom)

/-- The list is complete and non-redundant also when equivariance is required on
scheme fibre products. The principal isomorphism holds for every input object. -/
theorem twelve_scheme_actions :
    Nat.card RingClasses = 12 ∧ Function.Bijective listedRingClass ∧
    ∀ X : RingPair,
      (∃ e : pullback (projection ℚ X.A) (projection ℚ (H ℚ)) ≅
          pullback (projection ℚ X.A) (projection ℚ X.A),
        e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        e.hom ≫ pullback.snd _ _ = schemeAction X.rho) ∧
      (X.Eligible ↔ ∃! p : AffineEntry, (listedRingPair p).val.SchemeIso X) := by
  refine ⟨ringClasses_card, listedRingClass_bijective, fun X ↦ ⟨principal_spec X.torsor, ?_⟩⟩
  simp only [RingPair.schemeIso_iff]
  exact ring_exactly_once X

end

end Q478.Twelve.MuTwoAction
