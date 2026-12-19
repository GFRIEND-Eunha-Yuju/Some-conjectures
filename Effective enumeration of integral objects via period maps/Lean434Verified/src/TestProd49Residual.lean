import TestProd49

/-! # Removing a common Cartier factor

For `C ≤ I`, write `J = (C : I)` and `K = (I * J : C)`. If `C` is
Cartier, `C * K = I * J`. The support of `K` is exactly the locus where
`I` is not generated in the local ring by one non-zero-divisor. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false

namespace Positive.Whole.Prod49

universe u
variable {X Y : Scheme.{u}} {I C M : X.IdealSheafData} {p : Y ⟶ X}

/-- Remove `C` from `I * (C : I)`. The order of the arguments is `I, C`. -/
def residual (I C : X.IdealSheafData) : X.IdealSheafData :=
  (I * C.quotBy I).quotBy C

theorem mul_residual (hC : C.IsCartier) (I : X.IdealSheafData) :
    C * residual I C = I * C.quotBy I := by
  apply hC.mul_quotBy
  rw [mul_comm]
  exact quotBy_mul_le

/-- In particular a nonzero input ideal gives a nonzero residual ideal. -/
theorem le_residual (I C : X.IdealSheafData) : I ≤ residual I C := by
  apply le_quotBy_iff.mpr
  have h : C ≤ C.quotBy I := by
    rw [le_quotBy_iff, le_iff_stalk]
    intro x
    rw [stalk_mul]
    exact Ideal.mul_le_left
  rw [le_iff_stalk]
  intro x
  rw [stalk_mul, stalk_mul]
  exact Ideal.mul_mono le_rfl (stalk_mono h x)

theorem residual_ne_bot (hI : I ≠ ⊥) (C : X.IdealSheafData) : residual I C ≠ ⊥ :=
  ne_bot_of_le_ne_bot hI (le_residual I C)

variable [IsLocallyNoetherian X]

/-- The forward implication uses the product lemma, not cancellation of an
unknown generator of `I`. Finite generation identifies the quotient stalk. -/
theorem residual_stalk_eq_top_iff (hC : C.IsCartier) (hCI : C ≤ I) (x : X) :
    (residual I C).stalk x = ⊤ ↔ PrincipalCartier (I.stalk x) := by
  have eq := congrArg (fun L : X.IdealSheafData ↦ L.stalk x) (mul_residual hC I)
  rw [stalk_mul, stalk_mul, stalk_quotBy _ (fg I)] at eq
  constructor
  · intro ht
    rw [ht, Ideal.mul_top] at eq
    apply principalCartier_of_mul (J := (C.stalk x).quotBy (I.stalk x))
    rw [← eq]
    exact hC.principal x
  · intro hi
    apply (hC.principal x).mul_eq_mul_iff.mp
    rw [eq, hi.mul_quotBy (stalk_mono hCI x), Ideal.mul_top]

theorem mem_support_residual_iff (hC : C.IsCartier) (hCI : C ≤ I) (x : X) :
    x ∈ (residual I C).support ↔ ¬ PrincipalCartier (I.stalk x) := by
  rw [mem_support_iff_stalk_ne_top, ne_eq, residual_stalk_eq_top_iff hC hCI]

theorem support_residual (hC : C.IsCartier) (hCI : C ≤ I) :
    ((residual I C).support : Set X) = {x | ¬ PrincipalCartier (I.stalk x)} :=
  Set.ext (mem_support_residual_iff hC hCI)

/-- On each open where `I` is Cartier the residual ideal sheaf is the unit ideal. -/
theorem residual_comap_eq_top (hC : C.IsCartier) (hCI : C ≤ I)
    (f : Y ⟶ X) [IsOpenImmersion f] (hi : (I.comap f).IsCartier) :
    (residual I C).comap f = ⊤ := by
  apply ext_stalk
  intro y
  have hy := hi.principal y
  rw [stalk_comap] at hy
  have hx := PrincipalCartier.of_map (f.mapOs y)
    (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) hy
  rw [stalk_comap, (residual_stalk_eq_top_iff hC hCI _).mpr hx, Ideal.map_top, stalk_top]

/-- The general pullback step requires Cartierness of the pulled back `C`.
In particular, we do not commute ideal quotients with arbitrary pullback. -/
theorem isCartier_of_residual_comap (hC : C.IsCartier)
    (hc : (C.comap p).IsCartier) (hk : ((residual I C).comap p).IsCartier) :
    (I.comap p).IsCartier := by
  have h := hc.mul hk
  rw [← comap_mul, mul_residual hC, comap_mul] at h
  exact isCartier_of_mul_fg ((fg I).comap p) h

/-- Equivalently, the support consists of the points with no Cartier neighbourhood. -/
theorem mem_support_residual_iff_no_nhds (hC : C.IsCartier) (hCI : C ≤ I) (x : X) :
    x ∈ (residual I C).support ↔ ¬ ∃ U : X.Opens, x ∈ U ∧ (I.comap U.ι).IsCartier := by
  constructor
  · rintro hx ⟨U, hxU, hi⟩
    have hy : (⟨x, hxU⟩ : U) ∈ ((residual I C).comap U.ι).support := by
      rw [support_comap]
      exact hx
    rw [residual_comap_eq_top hC hCI U.ι hi, support_top] at hy
    exact hy
  · intro h
    by_contra hx
    let U : X.Opens := ⟨_, (residual I C).support.isClosed.isOpen_compl⟩
    have hk : (residual I C).comap U.ι = ⊤ := by
      rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
      exact fun y hy ↦ False.elim (y.2 hy)
    refine h ⟨U, hx, isCartier_of_residual_comap hC (hC.comap U.ι) ?_⟩
    rw [hk]
    exact isCartier_top

theorem isCartier_of_residual_dvd_of_comap (hC : C.IsCartier)
    (hp : M.IsBlowup p) (d : residual I C ∣ M) (hc : (C.comap p).IsCartier) :
    (I.comap p).IsCartier :=
  isCartier_of_residual_comap hC hc (factorCartier hp d)

end Positive.Whole.Prod49
