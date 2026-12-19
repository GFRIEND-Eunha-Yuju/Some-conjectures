import Q478.ConeNormal

/-!
# Actual fibres of the threefold in Theorem 7.1

We change scalars on the six generators of the open cone, including the inverse
of the product of the four denominators. The trace of `t` is one, so the
projection `x ↦ t*x + σ(t*x)` splits the fixed subring over every base.
-/

noncomputable section

namespace Q478.Cone.QuotientModel

open Q478.Branch
open scoped TensorProduct

namespace BaseChange

variable {L M B : Type*} [CommRing L] [CommRing M] [CommRing B]

/-- Evaluation on the equations with arbitrary change of coefficients. -/
def eval (s : L) (f : L →+* B) (x : Coord → B) (h : equations (f s) x) : Cover s →+* B :=
  let _ := f.toAlgebra
  (atSolution s x h).toRingHom

@[simp] theorem eval_coord (s : L) (f : L →+* B) (x : Coord → B) (h : equations (f s) x)
    (i : Coord) : eval s f x h (coord s i) = x i := by
  let _ := f.toAlgebra
  exact atSolution_coord s x h i

@[simp] theorem eval_scalar (s : L) (f : L →+* B) (x : Coord → B) (h : equations (f s) x)
    (l : L) : eval s f x h (algebraMap L (Cover s) l) = f l := by
  let _ := f.toAlgebra
  exact (atSolution s x h).commutes l

theorem hom_ext (s : L) {f g : Cover s →+* B}
    (hc : ∀ l, f (algebraMap L (Cover s) l) = g (algebraMap L (Cover s) l))
    (hx : ∀ i, f (coord s i) = g (coord s i)) : f = g := by
  let _ := (g.comp (algebraMap L (Cover s))).toAlgebra
  let f' : Cover s →ₐ[L] B := { f with commutes' := hc }
  let g' : Cover s →ₐ[L] B := { g with commutes' := fun _ ↦ rfl }
  exact congrArg AlgHom.toRingHom (cover_ext s (f := f') (g := g') hx)

theorem map_equations (u : L) (x : Coord → L) (h : equations u x) (g : L →+* B) :
    equations (g u) (fun i ↦ g (x i)) := by
  obtain ⟨ht, hc, hd, hw⟩ := h
  unfold equations
  simpa only [denom, map_mul, map_add, map_pow, map_sub, map_ofNat, map_one] using
    And.intro (congrArg g ht) (And.intro (congrArg g hc)
      (And.intro (congrArg g hd) (congrArg g hw)))

variable (s : L) (u : M) (g : L →+* M)

/-- The same cone coordinates after specializing the coefficient ring. -/
def change (hg : g s = u) : Cover s →+* Cover u :=
  eval s ((algebraMap M (Cover u)).comp g) (coord u) (by
    rw [RingHom.comp_apply, hg]
    exact coord_equations u)

@[simp] theorem change_coord (hg : g s = u) (i : Coord) :
    change s u g hg (coord s i) = coord u i := eval_coord _ _ _ _ _

@[simp] theorem change_scalar (hg : g s = u) (l : L) :
    change s u g hg (algebraMap L (Cover s) l) = algebraMap M (Cover u) (g l) :=
  eval_scalar _ _ _ _ _

theorem change_reflection (hg : g s = u) (x : Cover s) :
    change s u g hg (reflection s x) = reflection u (change s u g hg x) := by
  suffices e : (change s u g hg).comp (reflection s).toRingHom =
      (reflection u).toRingHom.comp (change s u g hg) from DFunLike.congr_fun e x
  apply hom_ext
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, change_scalar]
  · intro i
    cases i <;> simp [flipCoords]

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

section Tensor
variable [Algebra R B] [Algebra K M]

/-- Combine compatible coefficient and coordinate maps. -/
def extend (f : B →+* M)
    (h : ∀ r, f (algebraMap R B r) = algebraMap K M (algebraMap R K r)) :
    K ⊗[R] B →ₐ[K] M := by
  let _ : Algebra R M := ((algebraMap K M).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K M := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := M)
    fun _ ↦ rfl
  exact Algebra.TensorProduct.lift (Algebra.ofId K M) (⟨f, h⟩ : B →ₐ[R] M)
    (fun _ _ ↦ Commute.all _ _)

@[simp] theorem extend_tmul (f : B →+* M)
    (h : ∀ r, f (algebraMap R B r) = algebraMap K M (algebraMap R K r))
    (k : K) (x : B) : extend f h (k ⊗ₜ[R] x) = algebraMap K M k * f x := rfl

end Tensor

variable [Algebra R L] [Algebra K M] (e : K ⊗[R] L ≃ₐ[K] M)

def coeff : L →+* M := e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

@[simp] theorem coeff_apply (l : L) : coeff e l = e (1 ⊗ₜ[R] l) := rfl

theorem coeff_algebraMap (r : R) : coeff e (algebraMap R L r) =
    algebraMap K M (algebraMap R K r) := by
  rw [coeff_apply, ← Algebra.TensorProduct.algebraMap_apply',
    IsScalarTower.algebraMap_apply R K (K ⊗[R] L), AlgEquiv.commutes]

def forward (he : coeff e s = u) : K ⊗[R] Cover s →ₐ[K] Cover u :=
  extend (change s u (coeff e) he) (by
    intro r
    rw [IsScalarTower.algebraMap_apply R L (Cover s), change_scalar, coeff_algebraMap,
      IsScalarTower.algebraMap_apply K M (Cover u)])

def backwardCoeff : M →ₐ[K] K ⊗[R] Cover s :=
  (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom R L (Cover s))).comp
    e.symm.toAlgHom

@[simp] theorem backwardCoeff_coeff (l : L) :
    backwardCoeff s e (coeff e l) = 1 ⊗ₜ[R] algebraMap L (Cover s) l := by
  simp only [backwardCoeff, AlgHom.comp_apply, coeff_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  rfl

def backward (he : coeff e s = u) : Cover u →+* K ⊗[R] Cover s :=
  eval u (backwardCoeff s e).toRingHom (fun i ↦ (1 : K) ⊗ₜ[R] coord s i) (by
    change equations (backwardCoeff s e u) _
    rw [← he, backwardCoeff_coeff]
    exact map_equations (B := K ⊗[R] Cover s) _ _ (coord_equations s)
      (Algebra.TensorProduct.includeRight : Cover s →ₐ[R] K ⊗[R] Cover s).toRingHom)

@[simp] theorem backward_scalar (he : coeff e s = u) (m : M) :
    backward s u e he (algebraMap M (Cover u) m) = backwardCoeff s e m :=
  eval_scalar _ _ _ _ _

@[simp] theorem backward_coord (he : coeff e s = u) (i : Coord) :
    backward s u e he (coord u i) = 1 ⊗ₜ[R] coord s i := eval_coord _ _ _ _ _

@[simp] theorem forward_tmul (he : coeff e s = u) (k : K) (x : Cover s) :
    forward s u e he (k ⊗ₜ[R] x) = algebraMap K (Cover u) k * change s u (coeff e) he x := rfl

theorem backward_change (he : coeff e s = u) (x : Cover s) :
    backward s u e he (change s u (coeff e) he x) = 1 ⊗ₜ[R] x := by
  suffices h : (backward s u e he).comp (change s u (coeff e) he) =
      (Algebra.TensorProduct.includeRight : Cover s →ₐ[R] K ⊗[R] Cover s).toRingHom from
    DFunLike.congr_fun h x
  apply hom_ext (B := K ⊗[R] Cover s) s
  · intro l
    rw [RingHom.comp_apply, change_scalar, backward_scalar, backwardCoeff_coeff]
    rfl
  · intro i
    rw [RingHom.comp_apply, change_coord, backward_coord]
    rfl

set_option synthInstance.maxHeartbeats 250000 in
theorem backward_forward (he : coeff e s = u) (z : K ⊗[R] Cover s) :
    backward s u e he (forward s u e he z) = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add (forward s u e he) a b, map_add (backward s u e he), ha, hb]
  | tmul k x =>
    rw [forward_tmul, map_mul, backward_change, IsScalarTower.algebraMap_apply K M (Cover u),
      backward_scalar, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl

theorem forward_backwardCoeff (he : coeff e s = u) (m : M) :
    forward s u e he (backwardCoeff s e m) = algebraMap M (Cover u) m := by
  obtain ⟨p, rfl⟩ := e.surjective m
  simp only [backwardCoeff, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  induction p using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul k l =>
    have hl : e (k ⊗ₜ[R] l) = algebraMap K M k * coeff e l := by
      rw [coeff_apply, ← e.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    rw [Algebra.TensorProduct.map_tmul, forward_tmul, hl, map_mul,
      IsScalarTower.algebraMap_apply K M (Cover u)]
    exact congrArg (_ * ·) (change_scalar _ _ _ _ _)

theorem forward_backward (he : coeff e s = u) (x : Cover u) :
    forward s u e he (backward s u e he x) = x := by
  suffices h : (forward s u e he).toRingHom.comp (backward s u e he) =
      RingHom.id (Cover u) from DFunLike.congr_fun h x
  apply hom_ext
  · intro m
    rw [RingHom.comp_apply, backward_scalar]
    exact forward_backwardCoeff s u e he m
  · intro i
    simp

/-- Base change for the entire open cover, with the inverse coordinate `w`. -/
def coverEquiv (he : coeff e s = u) : K ⊗[R] Cover s ≃ₐ[K] Cover u :=
  AlgEquiv.ofBijective (forward s u e he) ⟨(Function.LeftInverse.injective
    (backward_forward s u e he)), Function.RightInverse.surjective (forward_backward s u e he)⟩

/-- A projection onto the invariants which requires no flatness of the base change. -/
def split : Cover s →ₗ[L] invariantRing s where
  toFun x := ⟨coord s .t * x + reflection s (coord s .t * x), by
    change reflection s (_ + _) = _
    rw [map_add, show reflection s (reflection s (coord s .t * x)) = coord s .t * x from
      AlgHom.congr_fun (reflection_sq s) _, add_comm, AlgHom.id_apply]⟩
  map_add' x y := by
    apply Subtype.ext
    change coord s .t * (x + y) + reflection s (coord s .t * (x + y)) =
      (coord s .t * x + reflection s (coord s .t * x)) +
        (coord s .t * y + reflection s (coord s .t * y))
    rw [mul_add, map_add, add_add_add_comm]
  map_smul' l x := by
    apply Subtype.ext
    change coord s .t * (l • x) + reflection s (coord s .t * (l • x)) =
      l • (coord s .t * x + reflection s (coord s .t * x))
    rw [mul_smul_comm, map_smul, smul_add]

theorem split_apply (x : Cover s) : (split s x).val =
    coord s .t * x + reflection s (coord s .t * x) := rfl

@[simp] theorem split_fixed (x : invariantRing s) : split s x.val = x := by
  apply Subtype.ext
  rw [split_apply, map_mul, reflection_coord, show reflection s x.val = x.val from x.property]
  simp only [flipCoords]
  ring

theorem change_split (hg : g s = u) (x : Cover s) :
    change s u g hg (split s x).val = (split u (change s u g hg x)).val := by
  rw [split_apply, split_apply, map_add, change_reflection, map_mul, change_coord]

variable (R K)

def inclusion : K ⊗[R] (invariantRing s) →ₐ[K] K ⊗[R] Cover s :=
  Algebra.TensorProduct.map (AlgHom.id K K) ((invariantRing s).val.restrictScalars R)

def retract : K ⊗[R] Cover s →ₗ[K] K ⊗[R] (invariantRing s) :=
  LinearMap.baseChange K ((split s).restrictScalars R)

@[simp] theorem inclusion_tmul (k : K) (x : invariantRing s) :
    inclusion s R K (k ⊗ₜ[R] x) = k ⊗ₜ[R] x.val := rfl

@[simp] theorem retract_tmul (k : K) (x : Cover s) :
    retract s R K (k ⊗ₜ[R] x) = k ⊗ₜ[R] split s x := rfl

@[simp] theorem retract_inclusion (z : K ⊗[R] (invariantRing s)) :
    retract s R K (inclusion s R K z) = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul k x => rw [inclusion_tmul, retract_tmul, split_fixed]

variable {R K}

theorem forward_retract (he : coeff e s = u) (z : K ⊗[R] Cover s) :
    forward s u e he (inclusion s R K (retract s R K z)) = (split u (forward s u e he z)).val := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]; rfl
  | tmul k x =>
    rw [retract_tmul, inclusion_tmul, forward_tmul, forward_tmul, change_split,
      IsScalarTower.algebraMap_apply K M (Cover u), ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul]
    rfl

def onFixed (he : coeff e s = u) : K ⊗[R] (invariantRing s) →ₐ[K] (invariantRing u) :=
  ((forward s u e he).comp (inclusion s R K)).codRestrict ((invariantRing u).restrictScalars K)
    (by
      intro z
      have h := forward_retract s u e he (inclusion s R K z)
      rw [retract_inclusion] at h
      change forward s u e he (inclusion s R K z) ∈ invariantRing u
      rw [h]
      exact (split u _).property)

/-- Taking the quotient commutes with the specified change of base, including
specialization to the branch point. The map is induced by the six coordinates. -/
def quotientEquiv (he : coeff e s = u) : K ⊗[R] (invariantRing s) ≃ₐ[K] (invariantRing u) := by
  apply AlgEquiv.ofBijective (onFixed s u e he)
  constructor
  · intro x y h
    apply Function.LeftInverse.injective (retract_inclusion s R K)
    apply Function.LeftInverse.injective (backward_forward s u e he)
    exact congrArg Subtype.val h
  · intro y
    refine ⟨retract s R K (backward s u e he y.val), Subtype.ext ?_⟩
    change forward s u e he (inclusion s R K (retract s R K _)) = _
    rw [forward_retract, forward_backward, split_fixed]

@[simp] theorem quotientEquiv_val (he : coeff e s = u) (z : K ⊗[R] (invariantRing s)) :
    (quotientEquiv s u e he z).val = coverEquiv s u e he (inclusion s R K z) := rfl

end BaseChange

open BaseChange

section ScalarFibres

variable (A : Type*) [CommRing A] [Algebra sixthRing A]

/-- The `s`-line remains a Laurent line after scalar extension. -/
def laurentChange : A ⊗[sixthRing] Laurent ≃ₐ[A] LaurentPolynomial A :=
  AddMonoidAlgebra.scalarTensorEquiv sixthRing A (M := ℤ)

abbrev fibreParameter : LaurentPolynomial A := LaurentPolynomial.T 1

theorem coeff_parameter : coeff (laurentChange A) parameter = fibreParameter A := by
  apply (laurentChange A).symm.injective
  rw [coeff_apply, AlgEquiv.symm_apply_apply]
  exact (AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := sixthRing) (1 : ℤ) (1 : A)).symm

/-- The scalar extension of the arithmetic cover is the open cone over `A[s,s⁻¹]`. -/
def coverFibreEquiv : A ⊗[sixthRing] Cover parameter ≃ₐ[A] Cover (fibreParameter A) :=
  coverEquiv parameter _ (laurentChange A) (coeff_parameter A)

/-- The actual arithmetic quotient after extension of scalars, described by the
original two quadrics, the parameter relation and the original involution. -/
def quotientFibreEquiv : A ⊗[sixthRing] QuotientRing ≃ₐ[A] (invariantRing (fibreParameter A)) :=
  quotientEquiv parameter _ (laurentChange A) (coeff_parameter A)

@[simp] theorem quotientFibreEquiv_val (z : A ⊗[sixthRing] QuotientRing) :
    (quotientFibreEquiv A z).val = coverFibreEquiv A (inclusion parameter sixthRing A z) := rfl

@[simp] theorem coverFibreEquiv_coord (i : Coord) :
    coverFibreEquiv A ((1 : A) ⊗ₜ[sixthRing] coord parameter i) = coord (fibreParameter A) i := by
  change forward parameter _ (laurentChange A) (coeff_parameter A)
    ((1 : A) ⊗ₜ[sixthRing] coord parameter i) = coord (fibreParameter A) i
  rw [forward_tmul, change_coord, map_one, one_mul]

@[simp] theorem quotientFibreEquiv_s :
    quotientFibreEquiv A ((1 : A) ⊗ₜ[sixthRing] sCoord) =
      algebraMap (LaurentPolynomial A) (invariantRing (fibreParameter A)) (fibreParameter A) := by
  apply Subtype.ext
  change forward parameter _ (laurentChange A) (coeff_parameter A)
    ((1 : A) ⊗ₜ[sixthRing] algebraMap Laurent (Cover parameter) parameter) =
    algebraMap (LaurentPolynomial A) (Cover (fibreParameter A)) (fibreParameter A)
  rw [forward_tmul, map_one, one_mul, change_scalar, coeff_parameter]

private theorem denom_unit_map {B : Type*} [CommRing B] (f : Laurent →+* B) :
    IsUnit (denom (0 : B) 0) := by
  simpa only [denom, map_mul, map_add, map_pow, map_zero, map_sub, map_ofNat, map_one]
    using vertex_denom_unit.map f

open Polynomial in
theorem laurent_krullDim (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B] :
    ringKrullDim (LaurentPolynomial B) = ringKrullDim B + 1 := by
  let S := LaurentPolynomial B
  apply le_antisymm
  · rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B[X] S))
      fun {p q} h ↦ (IsLocalization.orderEmbedding (Submonoid.powers (X : B[X])) S).strictMono
        (show p.asIdeal < q.asIdeal from h)
  · let f : S →+* B := LaurentPolynomial.eval₂ (RingHom.id B) 1
    have hf : Function.Surjective f := fun b ↦ ⟨LaurentPolynomial.C b,
      LaurentPolynomial.eval₂_C _ _ _⟩
    refine ringKrullDim_succ_le_of_surjective f hf (r := (X - 1 : B[X]).toLaurent)
      (mem_nonZeroDivisors_of_ne_zero ?_) ?_
    · apply (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr
      simpa using (X_sub_C_ne_zero (1 : B))
    · simp [f]

/-- Over every Noetherian domain over `ℤ[1/6]`, the open quotient adds three
Krull dimensions. This computes the tensor product itself. -/
theorem quotient_baseChange_dim [IsDomain A] [IsNoetherianRing A] :
    ringKrullDim (A ⊗[sixthRing] QuotientRing) = ringKrullDim A + 1 + 1 + 1 := by
  have : IsNoetherianRing (LaurentPolynomial A) := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial A)) _ inferInstance
  rw [ringKrullDim_eq_of_ringEquiv (quotientFibreEquiv A).toRingEquiv,
    invariantRing_dim_eq _ (denom_unit_map (coeff (laurentChange A))), laurent_krullDim]

end ScalarFibres

/-- Every field-valued fibre over the arithmetic base has dimension three. -/
theorem quotient_fibre_dim (K : Type*) [Field K] [Algebra sixthRing K] :
    ringKrullDim (K ⊗[sixthRing] QuotientRing) = 3 := by
  rw [quotient_baseChange_dim, ringKrullDim_eq_zero_of_field]
  norm_num

/-- The complex fibre of the *arithmetic* quotient of Theorem 7.1. -/
theorem complex_fibre_dim : ringKrullDim (ℂ ⊗[sixthRing] QuotientRing) = 3 :=
  quotient_fibre_dim ℂ

/-- The generic fibre on which the infinite family below lives. -/
theorem rational_fibre_dim : ringKrullDim (ℚ ⊗[sixthRing] QuotientRing) = 3 :=
  quotient_fibre_dim ℚ

section ParameterFibres

variable (B : Type*) [CommRing B] [Algebra Laurent B]

theorem coeff_rid : coeff (Algebra.TensorProduct.rid Laurent B B) parameter =
    algebraMap Laurent B parameter := by
  rw [coeff_apply, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

/-- Fixing the value of `s` in the equations gives the actual base change along
`Spec B → Spec ℤ[1/6][s,s⁻¹]`. -/
def parameterFibreEquiv : B ⊗[Laurent] QuotientRing ≃ₐ[B]
    (invariantRing (algebraMap Laurent B parameter)) :=
  quotientEquiv parameter _ (Algebra.TensorProduct.rid Laurent B B) (coeff_rid B)

/-- Relative dimension two over the parameter line, including its branch locus. -/
theorem parameter_baseChange_dim [IsDomain B] [IsNoetherianRing B] :
    ringKrullDim (B ⊗[Laurent] QuotientRing) = ringKrullDim B + 1 + 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (parameterFibreEquiv B).toRingEquiv,
    invariantRing_dim_eq _ (denom_unit_map (algebraMap Laurent B))]

end ParameterFibres

theorem parameter_fibre_dim (K : Type*) [Field K] [Algebra Laurent K] :
    ringKrullDim (K ⊗[Laurent] QuotientRing) = 2 := by
  rw [parameter_baseChange_dim, ringKrullDim_eq_zero_of_field]
  norm_num

/-- Descent of normality for the actual tensor product, assuming normality of
its open covering cone with the indicated equations. -/
theorem quotient_fibre_normal (A : Type*) [CommRing A] [Algebra sixthRing A]
    [IsDomain (Cover (fibreParameter A))] [IsIntegrallyClosed (Cover (fibreParameter A))] :
    IsIntegrallyClosed (A ⊗[sixthRing] QuotientRing) := by
  have := invariantRing_normal (fibreParameter A)
  exact IsIntegrallyClosed.of_equiv (quotientFibreEquiv A).toRingEquiv.symm

/-- The fibre rings in the residue-field convention of `Ideal.Fiber`. -/
theorem arithmetic_residue_fibre_dim (p : Ideal sixthRing) [p.IsPrime] :
    ringKrullDim (p.Fiber QuotientRing) = 3 :=
  quotient_fibre_dim p.ResidueField

theorem parameter_residue_fibre_dim (p : Ideal Laurent) [p.IsPrime] :
    ringKrullDim (p.Fiber QuotientRing) = 2 :=
  parameter_fibre_dim p.ResidueField

section Vertex

/-- Restrict a function on the actual fibre to the vertex line. -/
def fibreVertexMap (A : Type*) [CommRing A] [Algebra sixthRing A] :
    A ⊗[sixthRing] QuotientRing →ₐ[A] LaurentPolynomial A :=
  (laurentChange A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id A A) vertexMap)

theorem fibreVertexMap_tmul (A : Type*) [CommRing A] [Algebra sixthRing A]
    (a : A) (x : QuotientRing) :
    fibreVertexMap A (a ⊗ₜ[sixthRing] x) = laurentChange A (a ⊗ₜ[sixthRing] vertexMap x) := rfl

@[simp] theorem fibreVertexMap_s (A : Type*) [CommRing A] [Algebra sixthRing A] :
    fibreVertexMap A ((1 : A) ⊗ₜ[sixthRing] sCoord) = fibreParameter A := by
  rw [fibreVertexMap_tmul, vertexMap_s]
  exact coeff_parameter A

set_option synthInstance.maxHeartbeats 250000 in
theorem fibreVertexMap_surjective (A : Type*) [CommRing A] [Algebra sixthRing A] :
    Function.Surjective (fibreVertexMap A) := by
  intro y
  obtain ⟨z, rfl⟩ := (laurentChange A).surjective y
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨q, rfl⟩ := vertexMap_surjective x
    exact ⟨a ⊗ₜ[sixthRing] q, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

def fibreAtUnit (n : ℕ) : LaurentPolynomial ℚ →ₐ[ℚ] ℚ :=
  let f := (Algebra.ofId sixthRing ℚ).comp (atUnit (two_unit.pow (n + 1)).unit)
  (extend f.toRingHom (K := ℚ) (R := sixthRing) (fun r ↦ f.commutes r)).comp
    (laurentChange ℚ).symm.toAlgHom

/-- Rational points on the three-dimensional generic fibre, expressed on its
vertex Laurent line. -/
def genericPoint (n : ℕ) : ℚ ⊗[sixthRing] QuotientRing →ₐ[ℚ] ℚ :=
  (fibreAtUnit n).comp (fibreVertexMap ℚ)

@[simp] theorem genericPoint_tmul (n : ℕ) (q : ℚ) (x : QuotientRing) :
    genericPoint n (q ⊗ₜ[sixthRing] x) = q * rationalPoint n x := by
  rw [genericPoint, AlgHom.comp_apply, fibreVertexMap_tmul]
  simp only [fibreAtUnit, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    extend_tmul]
  rfl

@[simp] theorem genericPoint_s (n : ℕ) :
    genericPoint n ((1 : ℚ) ⊗ₜ[sixthRing] sCoord) = 2 ^ (n + 1) := by
  rw [genericPoint_tmul, one_mul, rationalPoint_s]

@[simp] theorem fibreAtUnit_T (n : ℕ) :
    fibreAtUnit n (fibreParameter ℚ) = 2 ^ (n + 1) := by
  rw [← fibreVertexMap_s, ← AlgHom.comp_apply]
  exact genericPoint_s n

theorem genericPoint_injective : Function.Injective genericPoint := by
  intro m n h
  apply rationalPoint_injective
  ext x
  simpa only [genericPoint_tmul, one_mul] using AlgHom.congr_fun h ((1 : ℚ) ⊗ₜ[sixthRing] x)

/-- No point lifts even as a ring homomorphism on the base-changed cover. -/
theorem genericPoint_no_lift (n : ℕ) :
    ¬ ∃ f : ℚ ⊗[sixthRing] Cover parameter →+* ℚ,
      ∀ x, f (inclusion parameter sixthRing ℚ x) = genericPoint n x := by
  rintro ⟨f, hf⟩
  let j : Cover parameter →ₐ[sixthRing] ℚ ⊗[sixthRing] Cover parameter :=
    Algebra.TensorProduct.includeRight
  refine no_rational_lift n ⟨f.comp j.toRingHom, ?_⟩
  intro x
  change f ((1 : ℚ) ⊗ₜ[sixthRing] x.val) = rationalPoint n x
  simpa only [inclusion_tmul, genericPoint_tmul, one_mul] using hf ((1 : ℚ) ⊗ₜ[sixthRing] x)

/-- The evaluations of a Laurent polynomial at infinitely many distinct units
separate elements. Clear the negative powers before applying the root bound. -/
private theorem laurent_separate {D : Type*} [CommRing D] [IsDomain D]
    (f : ℕ → LaurentPolynomial D →ₐ[D] D)
    (hf : Function.Injective fun n ↦ f n (LaurentPolynomial.T 1)) (x : LaurentPolynomial D) :
    (∀ n, f n x = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h n ↦ by rw [h, map_zero]⟩
  obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow x
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hf).mono ?_
    rintro _ ⟨n, rfl⟩
    have he : (f n).toRingHom.comp Polynomial.toLaurent =
        Polynomial.evalRingHom (f n (LaurentPolynomial.T 1)) := by
      apply Polynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, Polynomial.toLaurent_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_C]
        exact (f n).commutes a
      · rw [RingHom.comp_apply, Polynomial.toLaurent_X, Polynomial.coe_evalRingHom,
          Polynomial.eval_X]
        rfl
    change Polynomial.evalRingHom (f n (LaurentPolynomial.T 1)) p = 0
    rw [← he, RingHom.comp_apply, hp, map_mul]
    exact mul_eq_zero_of_left (h n) _
  apply (LaurentPolynomial.isUnit_T (R := D) k).mul_left_inj.mp
  rw [← hp, hz, map_zero, zero_mul]

/-- The integral family cuts out exactly the vertex, scheme-theoretically. -/
theorem integralPoint_vanishingIdeal :
    (⨅ n, RingHom.ker (integralPoint n)) = RingHom.ker vertexMap := by
  let f := fun n : ℕ ↦ atUnit (two_unit.pow (n + 1)).unit
  have hinj : Function.Injective (fun n ↦ f n (LaurentPolynomial.T 1)) := by
    intro m n h
    have he : integralPoint m sCoord = integralPoint n sCoord := by
      change f m (vertexMap sCoord) = f n (vertexMap sCoord)
      rw [vertexMap_s]
      exact h
    have e : rationalPoint m sCoord = rationalPoint n sCoord :=
      congrArg (Algebra.ofId sixthRing ℚ) he
    rw [rationalPoint_s, rationalPoint_s] at e
    exact Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective e)
  ext x
  rw [Ideal.mem_iInf]
  exact laurent_separate f hinj (vertexMap x)

/-- Normality of the schematic closure of the actual integral sections. -/
theorem integralPoint_closure_normal :
    IsIntegrallyClosed (QuotientRing ⧸ (⨅ n, RingHom.ker (integralPoint n))) := by
  rw [integralPoint_vanishingIdeal]
  exact vertex_ring_normal

theorem integralPoint_closure_dim :
    ringKrullDim (QuotientRing ⧸ (⨅ n, RingHom.ker (integralPoint n))) = 2 := by
  have : IsNoetherianRing sixthRing := is_noetherian_subring_closure _ (Set.finite_singleton _)
  rw [integralPoint_vanishingIdeal, ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := vertexMap.toRingHom) vertexMap_surjective),
    laurent_krullDim, sixth_dim]
  norm_num

/-- On the three-dimensional generic fibre, the points are dense in the vertex curve. -/
theorem genericPoint_vanishingIdeal :
    (⨅ n, RingHom.ker (genericPoint n)) = RingHom.ker (fibreVertexMap ℚ) := by
  have hinj : Function.Injective (fun n ↦ fibreAtUnit n (fibreParameter ℚ)) := by
    intro m n h
    simp only [fibreAtUnit_T] at h
    exact Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h)
  ext x
  rw [Ideal.mem_iInf]
  exact laurent_separate fibreAtUnit hinj (fibreVertexMap ℚ x)

/-- Coordinate ring of the schematic closure in the rational fibre. -/
def GenericPointClosure :=
  (ℚ ⊗[sixthRing] QuotientRing) ⧸ (⨅ n, RingHom.ker (genericPoint n))

private def closureEquivAux :
    ((ℚ ⊗[sixthRing] QuotientRing) ⧸ (⨅ n, RingHom.ker (genericPoint n))) ≃+*
      LaurentPolynomial ℚ :=
  (Ideal.quotEquivOfEq genericPoint_vanishingIdeal).trans
    (RingHom.quotientKerEquivOfSurjective (f := (fibreVertexMap ℚ).toRingHom)
      (fibreVertexMap_surjective ℚ))

-- Use the quotient's existing ring operations for the commutative instance.
@[instance_reducible] private def commRingOfEquiv {D E : Type*} [Ring D] [CommRing E] (e : D ≃+* E) : CommRing D :=
  { ‹Ring D› with mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm]) }

instance : CommRing GenericPointClosure := by
  unfold GenericPointClosure
  exact commRingOfEquiv closureEquivAux

/-- The closure of the infinite family has exactly the coordinate ring of `Gₘ`. -/
def genericPoint_closureEquiv : GenericPointClosure ≃+* LaurentPolynomial ℚ := closureEquivAux

theorem genericPoint_closure_dim :
    ringKrullDim GenericPointClosure = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv genericPoint_closureEquiv, laurent_krullDim,
    ringKrullDim_eq_zero_of_field, zero_add]

theorem genericPoint_closure_normal :
    IsIntegrallyClosed GenericPointClosure := by
  have : IsIntegrallyClosed (LaurentPolynomial ℚ) := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Polynomial.X_ne_zero (R := ℚ)))
  exact IsIntegrallyClosed.of_equiv genericPoint_closureEquiv.symm

/-- Infinitely many rational points of the actual threefold extend to integral
sections, and none lift to the actual rational fibre of the cover. -/
theorem infinite_genericPoints_without_lift :
    {p : ℚ ⊗[sixthRing] QuotientRing →ₐ[ℚ] ℚ |
      (∃ q : QuotientRing →ₐ[sixthRing] sixthRing,
        ∀ x, p ((1 : ℚ) ⊗ₜ[sixthRing] x) = algebraMap sixthRing ℚ (q x)) ∧
      ¬ ∃ f : ℚ ⊗[sixthRing] Cover parameter →+* ℚ,
        ∀ x, f (inclusion parameter sixthRing ℚ x) = p x}.Infinite := by
  refine (Set.infinite_range_of_injective genericPoint_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨integralPoint n, fun x ↦ ?_⟩, genericPoint_no_lift n⟩
  rw [genericPoint_tmul, one_mul]
  rfl

end Vertex

end Q478.Cone.QuotientModel
