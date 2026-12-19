import Q478.ConeDimension
import Q478.LegendreProduct

/-!
# The geometric complex fibre of the cone quotient in §7

The points of the arithmetic tensor product evaluate the six invariant functions
used by the complex period model. We identify the fibres of restriction with the
orbits of the simultaneous involution, including the fixed point.
-/

noncomputable section

namespace Q478.Cone.QuotientModel.ComplexFibre

open Q478.Branch Q478.Twelve.LegendreProduct Q478.Twelve.LegendreProduct.Cone
open scoped TensorProduct

set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 250000

abbrev Point := (ℂ ⊗[sixthRing] QuotientRing) →ₐ[ℂ] ℂ
abbrev s := fibreParameter ℂ
abbrev B := Cover s
abbrev A := ↥(invariantRing s)
abbrev CoverPoint := B →ₐ[ℂ] ℂ

/-- Lying over followed by an embedding of the integral residue extension. -/
private theorem extendPoint {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S]
    [Algebra.IsIntegral R S] (f : R →ₐ[ℂ] ℂ) :
    ∃ g : S →ₐ[ℂ] ℂ, ∀ x, g (algebraMap R S x) = f x := by
  let p := RingHom.ker f.toRingHom
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective f.toRingHom
    (fun z ↦ ⟨algebraMap ℂ R z, f.commutes z⟩)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
  let _ := Ideal.Quotient.field p
  let _ : Algebra (R ⧸ p) ℂ := f.toRingHom.kerLift.toAlgebra
  let e : S ⧸ q →ₐ[R ⧸ p] ℂ := IsAlgClosed.lift
  let g := e.toRingHom.comp (Ideal.Quotient.mk q)
  have hg (x : R) : g (algebraMap R S x) = f x := e.commutes (Ideal.Quotient.mk p x)
  refine ⟨{ g with commutes' := ?_ }, hg⟩
  intro z
  change g (algebraMap ℂ S z) = _
  rw [IsScalarTower.algebraMap_apply ℂ R S, hg, f.commutes]

/-- The actual map of the complex fibre, by restriction to invariant functions. -/
def restrict (g : CoverPoint) : Point :=
  (g.comp ((invariantRing s).val.restrictScalars ℂ)).comp (quotientFibreEquiv ℂ).toAlgHom

theorem restrict_surjective : Function.Surjective restrict := by
  intro f
  have : Algebra.IsIntegral A B := cover_integral s
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    Subtype.val_injective
  obtain ⟨g, hg⟩ := extendPoint (S := B) (f.comp (quotientFibreEquiv ℂ).symm.toAlgHom)
  refine ⟨g, AlgHom.ext fun x ↦ ?_⟩
  exact (hg (quotientFibreEquiv ℂ x)).trans (congrArg f ((quotientFibreEquiv ℂ).symm_apply_apply x))

def upstairs (g : CoverPoint) : Upstairs :=
  ((g (coord s .t), g (coord s .a), g (coord s .b)), g (coord s .c), g (coord s .d))

private theorem satisfies (g : CoverPoint) :
    equations (g (algebraMap _ B s)) (fun i ↦ g (coord s i)) :=
  BaseChange.map_equations _ _ (coord_equations s) g.toRingHom

private theorem valid_iff_ne (t : ℂ) : Valid t ↔ t * (1-t) ≠ 0 := by
  rw [Valid, mul_ne_zero_iff, sub_ne_zero]
  exact and_congr_right fun _ ↦ ne_comm

theorem upstairs_mem (g : CoverPoint) : upstairs g ∈ cover := by
  obtain ⟨ht, hc, hd, hw⟩ := satisfies g
  have hs := ((LaurentPolynomial.isUnit_T (R := ℂ) 1).map
    (algebraMap (LaurentPolynomial ℂ) B)).map g
  refine ⟨⟨(valid_iff_ne _).mpr (ne_of_eq_of_ne ht hs.ne_zero), ?_⟩, hc, hd⟩
  have hu := (isUnit_iff_exists_inv.mpr ⟨_, hw⟩).ne_zero
  simpa only [upstairs, Valid, denom, mul_ne_zero_iff, sub_ne_zero, and_assoc] using hu

private theorem scalar_ext {g h : CoverPoint} (ht : g (coord s .t) = h (coord s .t)) :
    g.toRingHom.comp (algebraMap (LaurentPolynomial ℂ) B) =
    h.toRingHom.comp (algebraMap (LaurentPolynomial ℂ) B) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
  apply Polynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
    exact (g.commutes z).trans (h.commutes z).symm
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
    exact (satisfies g).1.symm.trans ((congrArg (fun z : ℂ ↦ z * (1-z)) ht).trans
      (satisfies h).1)

/-- The Laurent parameter and the auxiliary inverse are determined by the five coordinates. -/
theorem upstairs_injective : Function.Injective upstairs := by
  intro g h e
  simp only [upstairs, Prod.mk.injEq] at e
  obtain ⟨⟨ht, ha, hb⟩, hc, hd⟩ := e
  suffices H : g.toRingHom = h.toRingHom from
    AlgHom.ext fun x ↦ congrArg (fun f : B →+* ℂ ↦ f x) H
  refine BaseChange.hom_ext s (fun l ↦ congrArg (fun f : LaurentPolynomial ℂ →+* ℂ ↦ f l)
    (scalar_ext ht)) ?_
  intro i
  cases i with
  | t => exact ht
  | a => exact ha
  | b => exact hb
  | c => exact hc
  | d => exact hd
  | w =>
    have hw := (satisfies g).2.2.2
    dsimp only at hw
    rw [ha, hb, mul_comm] at hw
    exact left_inv_eq_right_inv hw (satisfies h).2.2.2

private def atComplexSolution (u : ℂˣ) (y : Coord → ℂ) (hy : equations u.val y) : CoverPoint := by
  let f := LaurentPolynomial.eval₂ (RingHom.id ℂ) u
  have hf : f s = u.val := by
    change LaurentPolynomial.eval₂ (RingHom.id ℂ) u (LaurentPolynomial.T 1) = u.val
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have he : equations (f s) y := by rw [hf]; exact hy
  let k := BaseChange.eval s f y he
  have hk (z : ℂ) : k (algebraMap ℂ B z) = algebraMap ℂ ℂ z := by
    rw [IsScalarTower.algebraMap_apply ℂ (LaurentPolynomial ℂ) B]
    exact (BaseChange.eval_scalar s f y he (algebraMap ℂ (LaurentPolynomial ℂ) z)).trans
      (LaurentPolynomial.eval₂_C (RingHom.id ℂ) u z)
  exact { k with commutes' := hk }

private theorem atComplexSolution_coord (u : ℂˣ) (y : Coord → ℂ) (hy : equations u.val y)
    (i : Coord) : atComplexSolution u y hy (coord s i) = y i := by
  have h : equations (LaurentPolynomial.eval₂ (RingHom.id ℂ) u s) y := by
    unfold s fibreParameter
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    exact hy
  exact BaseChange.eval_coord s (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) y h i

private theorem upstairs_surjective (p : Upstairs) (hp : p ∈ cover) :
    ∃ g : CoverPoint, upstairs g = p := by
  rcases p with ⟨⟨t, a, b⟩, c, d⟩
  have hs := (valid_iff_ne t).mp hp.1.1
  have ho : coneOpen (t,a,b,c,d) := ⟨hp.2, hs, hp.1.2.1.1, hp.1.2.1.2, hp.1.2.2⟩
  obtain ⟨w, hw, _⟩ := (coneOpen_iff hs _).mp ⟨ho, rfl⟩
  refine ⟨atComplexSolution (Units.mk0 _ hs) (withInverse (t,a,b,c,d) w) hw, ?_⟩
  have he := atComplexSolution_coord (Units.mk0 _ hs) (withInverse (t,a,b,c,d) w) hw
  exact Prod.ext (Prod.ext (he .t) (Prod.ext (he .a) (he .b))) (Prod.ext (he .c) (he .d))

def coverPointsEquiv : CoverPoint ≃ ↥cover :=
  Equiv.ofBijective (fun g ↦ ⟨upstairs g, upstairs_mem g⟩)
    ⟨fun _ _ h ↦ upstairs_injective (congrArg Subtype.val h), by
      rintro ⟨p, hp⟩
      obtain ⟨g, hg⟩ := upstairs_surjective p hp
      exact ⟨g, Subtype.ext hg⟩⟩

/-! ## The six regular functions on the original arithmetic quotient -/

def aCoord : QuotientRing := ⟨coord parameter .a, reflection_coord _ _⟩
def bCoord : QuotientRing := ⟨coord parameter .b, reflection_coord _ _⟩

def cdCoord : QuotientRing := ⟨coord parameter .c * coord parameter .d, by
  change reflection parameter (_ * _) = _ * _
  simp only [map_mul, reflection_coord, flipCoords]
  ring⟩

def tcCoord : QuotientRing := ⟨(2 * coord parameter .t - 1) * coord parameter .c, by
  change reflection parameter (_ * _) = _ * _
  simp only [map_mul, map_sub, map_one, map_ofNat, reflection_coord, flipCoords]
  ring⟩

def tdCoord : QuotientRing := ⟨(2 * coord parameter .t - 1) * coord parameter .d, by
  change reflection parameter (_ * _) = _ * _
  simp only [map_mul, map_sub, map_one, map_ofNat, reflection_coord, flipCoords]
  ring⟩

/-- Evaluation uses the original arithmetic functions, extended by `1 ⊗ -`. -/
def coordinates (f : Point) : Ambient :=
  ((f (1 ⊗ₜ[sixthRing] sCoord), f (1 ⊗ₜ[sixthRing] aCoord), f (1 ⊗ₜ[sixthRing] bCoord)),
    f (1 ⊗ₜ[sixthRing] cdCoord), f (1 ⊗ₜ[sixthRing] tcCoord), f (1 ⊗ₜ[sixthRing] tdCoord))

private theorem restrict_tmul (g : CoverPoint) (x : QuotientRing) :
    restrict g (1 ⊗ₜ[sixthRing] x) = g (BaseChange.coeff (coverFibreEquiv ℂ) x.val) := rfl

private theorem coeff_coord (i : Coord) :
    BaseChange.coeff (coverFibreEquiv ℂ) (coord parameter i) = coord s i :=
  coverFibreEquiv_coord ℂ i

/-- The evaluation square commutes even at the fixed point of the involution. -/
theorem coordinates_restrict (g : CoverPoint) :
    coordinates (restrict g) = invariants (upstairs g) := by
  have hs : restrict g (1 ⊗ₜ[sixthRing] sCoord) = g (algebraMap _ B s) := by
    change g (quotientFibreEquiv ℂ (1 ⊗ₜ[sixthRing] sCoord)).val = _
    rw [quotientFibreEquiv_s]
    rfl
  unfold coordinates
  rw [hs]
  simp only [restrict_tmul, aCoord, bCoord, cdCoord, tcCoord, tdCoord, map_mul, map_sub,
    map_one, map_ofNat, coeff_coord, invariants, upstairs, Prod.mk.injEq, and_true]
  exact (satisfies g).1.symm

/-- Precomposition with the algebraic reflection realizes the stated sign action. -/
def conjugate (g : CoverPoint) : CoverPoint := g.comp ((reflection s).restrictScalars ℂ)

theorem upstairs_conjugate (g : CoverPoint) : upstairs (conjugate g) = involution (upstairs g) := by
  have he (i : Coord) : conjugate g (coord s i) = g (flipCoords (coord s) i) :=
    congrArg g (reflection_coord _ i)
  simp only [upstairs, he, involution, flipCoords, map_sub, map_one, map_neg]

theorem restrict_conjugate (g : CoverPoint) : restrict (conjugate g) = restrict g := by
  apply AlgHom.ext
  intro x
  exact congrArg g (show reflection s (quotientFibreEquiv ℂ x).val = (quotientFibreEquiv ℂ x).val
    from (quotientFibreEquiv ℂ x).property)

/-- Precisely the orbits of `(t,a,b,c,d) ↦ (1-t,a,b,-c,-d)` are identified. -/
theorem restrict_eq_iff (g h : CoverPoint) :
    restrict g = restrict h ↔ upstairs g = upstairs h ∨ upstairs g = involution (upstairs h) := by
  constructor
  · intro e
    apply (invariants_eq_iff (upstairs_mem g).2 (upstairs_mem h).2).mp
    rw [← coordinates_restrict, ← coordinates_restrict, e]
  · rintro (he | he)
    · exact congrArg restrict (upstairs_injective he)
    · rw [upstairs_injective (he.trans (upstairs_conjugate h).symm), restrict_conjugate]

theorem coordinates_injective : Function.Injective coordinates := by
  intro x y e
  obtain ⟨g, rfl⟩ := restrict_surjective x
  obtain ⟨h, rfl⟩ := restrict_surjective y
  rw [coordinates_restrict, coordinates_restrict] at e
  exact (restrict_eq_iff g h).mpr ((invariants_eq_iff (upstairs_mem g).2 (upstairs_mem h).2).mp e)

theorem range_coordinates : Set.range coordinates = X := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := restrict_surjective f
    exact ⟨upstairs g, upstairs_mem g, (coordinates_restrict g).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨g, rfl⟩ := upstairs_surjective p hp
    exact ⟨restrict g, coordinates_restrict g⟩

/-- Complex points of the actual scalar extension, in the period model's coordinates. -/
def pointsEquiv : Point ≃ ↥X :=
  Equiv.ofBijective (fun x ↦ ⟨coordinates x, range_coordinates ▸ Set.mem_range_self x⟩)
    ⟨fun _ _ h ↦ coordinates_injective (congrArg Subtype.val h), by
      rintro ⟨p, hp⟩
      rw [← range_coordinates] at hp
      obtain ⟨x, hx⟩ := hp
      exact ⟨x, Subtype.ext hx⟩⟩

theorem pointsEquiv_val (x : Point) : (pointsEquiv x).val = coordinates x := rfl

/-- Restrict the point with these five coordinates to the invariant subring. -/
def projectPoint (p : ↥cover) : Point := restrict (coverPointsEquiv.symm p)

theorem coordinates_projectPoint (p : ↥cover) :
    coordinates (projectPoint p) = invariants p.val := by
  rw [projectPoint, coordinates_restrict]
  exact congrArg invariants (congrArg Subtype.val (coverPointsEquiv.apply_symm_apply p))

theorem projectPoint_surjective : Function.Surjective projectPoint :=
  restrict_surjective.comp coverPointsEquiv.symm.surjective

theorem projectPoint_eq_iff (p q : ↥cover) :
    projectPoint p = projectPoint q ↔ p.val = q.val ∨ p.val = involution q.val := by
  rw [← coordinates_injective.eq_iff, coordinates_projectPoint, coordinates_projectPoint]
  exact invariants_eq_iff p.property.2 q.property.2

/-- The two-element orbits, with the one fixed point allowed. -/
def signOrbits : Setoid ↥cover where
  r p q := p.val = q.val ∨ p.val = involution q.val
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun {p q} h ↦ (projectPoint_eq_iff q p).mp ((projectPoint_eq_iff p q).mpr h).symm,
    fun {p q r} h k ↦ (projectPoint_eq_iff p r).mp
      (((projectPoint_eq_iff p q).mpr h).trans ((projectPoint_eq_iff q r).mpr k))⟩

/-- The geometric fibre points are exactly the sign quotient of the open cone. -/
def orbitEquiv : Quotient signOrbits ≃ Point :=
  Equiv.ofBijective (Quotient.lift projectPoint (fun p q ↦ (projectPoint_eq_iff p q).mpr)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ p
      induction y using Quotient.inductionOn with | _ q
      exact fun h ↦ Quotient.sound ((projectPoint_eq_iff p q).mp h)
    · intro x
      obtain ⟨p, rfl⟩ := projectPoint_surjective x
      exact ⟨Quotient.mk signOrbits p, rfl⟩)

theorem orbitEquiv_mk (p : ↥cover) : orbitEquiv (Quotient.mk signOrbits p) = projectPoint p := rfl

/-! ## The product period on the geometric fibre -/

def period (x : Point) : Target 3 := periodMap (coordinates x)

theorem period_projectPoint (p : ↥cover) :
    period (projectPoint p) = productPeriod (params p.val) := by
  rw [period, coordinates_projectPoint, period_invariants]

theorem period_finite_fibres (q : Target 3) : {x : Point | period x = q}.Finite := by
  refine ((finite_fibers q).preimage coordinates_injective.injOn).subset ?_
  intro x hx
  exact ⟨(pointsEquiv x).property, hx⟩

end Q478.Cone.QuotientModel.ComplexFibre

end
