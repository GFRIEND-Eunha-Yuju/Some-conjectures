import TestMovingApply

/-!
# Finite dimensionality for the Picard-number test (local support only)

Source: OAI, `OAI/NumberTheory/Vojta/Geometry/Numerical/` (Apache-2.0).
The pinned bridge build does not ship the `FiniteDimension` olean or the
four numerical dependencies below. Re-elaborate their proofs here in a
separate namespace, using only the bridge import. For `ChernClasses.fp`
use smoothness and `vb_of_strict` rather than the general `Admissible`
theory. No smoothness is imposed on the test curves themselves.

This matters even in rank zero: `finrank` by itself does not rule out an
infinite-dimensional space. In a full OAI build use `nOne_finite` directly.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

/- ResidueTheorem.lean; original SHA256 fc0f9106bcf4666720bd1e2757e3231ed2c291584c59e7de158896312cbae5ab -/
/-!
# Residue theorem by finite-rank trace

For rings R over a field k with fraction field F and all nonzero elements
generating ideals of finite codimension, we construct residue functionals.
Model multiplication by f on Q = F/R by
a Toeplitz operator T(f) (first lift linearly to F, multiply,
then project). This respects multiplication up to finite-rank errors as
denominators generate ideals of finite codimension.

Define Res(a db) to be the trace of T(b) T(a) - T(a) T(b). Leibniz
follows because altering an entry of a commutator by a finite-rank
operator does not change the commutator trace. If b is in R and nonzero, T(b)
is surjective with right inverse T(1/b), and Res(db/b) thus computes
the index (dimension of the kernel = dim R/(b)).

For a family of such rings with finite principal parts property, suppose
the natural map h : F → ⨁ Q is Fredholm (as on a proper curve). Then h
intertwines multiplication with ⨁ T up to finite-rank error. Thus
commutator traces vanish globally since the multiplication operators
commute exactly (`charge_zero`). This proves vanishing of the sum of
residues.

This is a variant of Tate's proof of the residue theorem; we work
purely algebraically and avoid traces of more general finite-potent
operators.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.PicOne44Finite

variable {k M N P : Type} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

def FiniteRank (f : M →ₗ[k] N) : Prop := FiniteDimensional k (LinearMap.range f)

namespace FiniteRank

variable {f g : M →ₗ[k] N}

theorem pre (hf : FiniteRank f) (h : P →ₗ[k] M) : FiniteRank (f ∘ₗ h) := by
  unfold FiniteRank at hf ⊢
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range ..)

theorem post (hf : FiniteRank f) (h : N →ₗ[k] P) : FiniteRank (h ∘ₗ f) := by
  unfold FiniteRank at hf ⊢
  rw [LinearMap.range_comp]; infer_instance

theorem add (hf : FiniteRank f) (hg : FiniteRank g) : FiniteRank (f + g) := by
  unfold FiniteRank at hf hg ⊢
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le ..)

theorem neg (hf : FiniteRank f) : FiniteRank (-f) := by
  exact hf.post (-LinearMap.id)

theorem sub (hf : FiniteRank f) (hg : FiniteRank g) : FiniteRank (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem zero : FiniteRank (0 : M →ₗ[k] N) := by rw [FiniteRank, LinearMap.range_zero]; infer_instance

theorem sum {I : Type} (s : Finset I) (f : I → M →ₗ[k] N) (hf : ∀ i, FiniteRank (f i)) :
    FiniteRank (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s h ih => rw [Finset.sum_insert h]; exact (hf i).add ih

theorem of_range_le {W : Submodule k N} [FiniteDimensional k W] (h : LinearMap.range f ≤ W) :
    FiniteRank f :=
  Submodule.finiteDimensional_of_le h

theorem of_source [FiniteDimensional k M] : FiniteRank f := by unfold FiniteRank; infer_instance

end FiniteRank

/-- Arbitrary linear extension of the finite-rank trace. -/
theorem trace_exists :
    ∃ τ : (M →ₗ[k] M) →ₗ[k] k, ∀ (v : M) (f : M →ₗ[k] k), τ (f.smulRight v) = f v := by
  classical
  let I := Module.Free.ChooseBasisIndex k M
  let b : Module.Basis I k M := Module.Free.chooseBasis k M
  obtain ⟨l, hl⟩ := (Finsupp.lcoeFun : (I →₀ k) →ₗ[k] _).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  let diag : (M →ₗ[k] M) →ₗ[k] (I → k) := LinearMap.pi fun i => b.coord i ∘ₗ LinearMap.applyₗ (b i)
  let sum := Finsupp.linearCombination k (fun _ : I => (1 : k))
  let τ := sum ∘ₗ l ∘ₗ diag
  suffices ∀ f : M →ₗ[k] k, τ ∘ₗ f.smulRightₗ = f from
    ⟨τ, fun v f => DFunLike.congr_fun (this f) v⟩
  intro f
  refine b.ext fun i => ?_
  change sum (l (diag (f.smulRight (b i)))) = f (b i)
  have e : diag (f.smulRight (b i)) = Finsupp.lcoeFun (R := k) (Finsupp.single i (f (b i))) := by
    funext j
    change b.coord j (f (b j) • b i) = Finsupp.single i (f (b i)) j
    by_cases hij : i = j <;> simp [hij]
  rw [e, ← LinearMap.comp_apply l, hl]
  simp [sum]

def tr : (M →ₗ[k] M) →ₗ[k] k := trace_exists.choose

theorem tr_rank_one (f : M →ₗ[k] k) (v : M) : tr (f.smulRight v) = f v :=
  trace_exists.choose_spec v f

/-- Compute on an operator factored through a finite-dimensional space. -/
theorem tr_via {I : Type} [Fintype I] (b : Module.Basis I k P) (f : P →ₗ[k] M) (g : M →ₗ[k] P) :
    tr (f ∘ₗ g) = ∑ i, b.coord i (g (f (b i))) := by
  have : f ∘ₗ g = ∑ i, (b.coord i ∘ₗ g).smulRight (f (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.comp_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      map_sum, map_smul] using congrArg f (b.sum_repr (g x)).symm
  rw [this, map_sum]
  simp only [tr_rank_one, LinearMap.comp_apply]

theorem tr_cyclic {f : M →ₗ[k] N} (hf : FiniteRank f) (g : N →ₗ[k] M) :
    tr (f ∘ₗ g) = tr (g ∘ₗ f) := by
  unfold FiniteRank at hf
  let b := Module.finBasis k (LinearMap.range f)
  exact (tr_via b (LinearMap.range f).subtype (f.rangeRestrict ∘ₗ g)).trans
    (tr_via b (g ∘ₗ (LinearMap.range f).subtype) f.rangeRestrict).symm

def charge (A B : M →ₗ[k] M) : k := tr (B ∘ₗ A) - tr (A ∘ₗ B)

theorem charge_congr {A A' B B' : M →ₗ[k] M} (ha : FiniteRank (A - A')) (hb : FiniteRank (B - B')) :
    charge A B = charge A' B' := by
  have a := tr_cyclic ha B
  have b := tr_cyclic hb A'
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub] at a b
  unfold charge
  rw [sub_eq_sub_iff_sub_eq_sub] at a b
  exact Eq.trans (by simpa using congrArg Neg.neg a) b

private theorem charge_factor_zero
    (A B : M →ₗ[k] M) (h : M →ₗ[k] N) (g : N →ₗ[k] M)
    (hg : FiniteRank (g ∘ₗ h - LinearMap.id)) (comm : A ∘ₗ B = B ∘ₗ A) :
    charge (h ∘ₗ A ∘ₗ g) (h ∘ₗ B ∘ₗ g) = 0 := by
  let D := g ∘ₗ h - LinearMap.id
  have w (P Q : M →ₗ[k] M) :
      tr ((h ∘ₗ P ∘ₗ g) ∘ₗ (h ∘ₗ Q ∘ₗ g)) =
      (tr ((D ∘ₗ Q) ∘ₗ (D ∘ₗ P)) + tr (D ∘ₗ (Q ∘ₗ P))) +
        tr (h ∘ₗ (P ∘ₗ Q) ∘ₗ g) := by
    have e : g ∘ₗ h = D + LinearMap.id := (sub_add_cancel ..).symm
    change tr ((h ∘ₗ P) ∘ₗ ((g ∘ₗ h) ∘ₗ Q ∘ₗ g)) = _
    rw [e, LinearMap.add_comp, LinearMap.comp_add, map_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← tr_cyclic (show FiniteRank (D ∘ₗ Q ∘ₗ g) from hg.pre _)]
    change tr ((D ∘ₗ Q) ∘ₗ ((g ∘ₗ h) ∘ₗ P)) = _
    rw [e, LinearMap.add_comp, LinearMap.comp_add, map_add]
    rfl
  rw [charge, w, w, comm, tr_cyclic (show FiniteRank (D ∘ₗ A) from hg.pre _), sub_self]

theorem charge_zero
    (A B : M →ₗ[k] M) (A' B' : N →ₗ[k] N)
    (h : M →ₗ[k] N) [FiniteDimensional k (LinearMap.ker h)]
    [FiniteDimensional k (N ⧸ LinearMap.range h)]
    (ha : FiniteRank (A' ∘ₗ h - h ∘ₗ A)) (hb : FiniteRank (B' ∘ₗ h - h ∘ₗ B))
    (comm : A ∘ₗ B = B ∘ₗ A) :
    charge A' B' = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : N →ₗ[k] M, h ∘ₗ g ∘ₗ h = h := by
    obtain ⟨p, hp⟩ := (LinearMap.range h).subtype.exists_leftInverse_of_injective (by simp)
    obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective (by simp)
    refine ⟨s ∘ₗ p, ?_⟩
    let i := (LinearMap.range h).subtype
    change i ∘ₗ (h.rangeRestrict ∘ₗ s) ∘ₗ (p ∘ₗ (LinearMap.range h).subtype) ∘ₗ h.rangeRestrict = _
    rw [hp, hs]; rfl
  have eg : FiniteRank (g ∘ₗ h - LinearMap.id) := by
    apply FiniteRank.of_range_le (W := LinearMap.ker h)
    rw [LinearMap.range_le_ker_iff, LinearMap.comp_sub, LinearMap.comp_id, hg, sub_self]
  have eh : FiniteRank (LinearMap.id - h ∘ₗ g) := by
    have k : LinearMap.range h ≤ LinearMap.ker (LinearMap.id - h ∘ₗ g) := by
      rw [LinearMap.range_le_ker_iff, LinearMap.sub_comp, LinearMap.id_comp,
        LinearMap.comp_assoc, hg, sub_self]
    exact (FiniteRank.of_source (f := (LinearMap.range h).liftQ _ k)).pre (LinearMap.range h).mkQ
  have near (A A') (z : FiniteRank (A' ∘ₗ h - h ∘ₗ A)) : FiniteRank (A' - h ∘ₗ A ∘ₗ g) := by
    have := (eh.post A').add (z.pre g)
    rw [LinearMap.comp_sub, LinearMap.comp_id, LinearMap.sub_comp, LinearMap.comp_assoc g h A',
      sub_add_sub_cancel] at this
    exact this
  exact (charge_congr (near _ _ ha) (near _ _ hb)).trans (charge_factor_zero A B h g eg comm)

def chargeLin (B : M →ₗ[k] M) : (M →ₗ[k] M) →ₗ[k] k where
  toFun A := charge A B
  map_add' A C := by simp only [charge, LinearMap.comp_add, LinearMap.add_comp, map_add]; abel
  map_smul' r A := by simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]

variable {F : Type} [Field F] [Algebra k F]

theorem residue_exists (T : F →ₗ[k] M →ₗ[k] M) (one : T 1 = LinearMap.id)
    (mul : ∀ a b, FiniteRank (T (a*b) - T a ∘ₗ T b)) :
    ∃ r : Ω[F⁄k] →ₗ[k] k, ∀ a b, r (a • KaehlerDifferential.D k F b) = charge (T a) (T b) := by
  let : Module F (F →ₗ[k] k) := {
    smul := fun a w => w ∘ₗ LinearMap.mulRight k a
    one_smul := by intro w; ext b; change w (b*1) = _; rw [mul_one]
    mul_smul := by intro a c w; ext b; change w (b*(a*c)) = w (b*a*c); rw [mul_assoc]
    smul_zero := by intros; rfl
    smul_add := by intros; rfl
    add_smul := by intro a c w; ext b; change w (b*(a+c)) = w (b*a) + w (b*c); rw [mul_add, map_add]
    zero_smul := by intro w; ext b; change w (b*0) = 0; rw [mul_zero, map_zero]
  }
  let : IsScalarTower k F (F →ₗ[k] k) := by
    constructor
    intro c a w
    ext b
    change w (b * (c • a)) = c • w (b * a)
    rw [mul_smul_comm, map_smul]
  let d : Derivation k F (F →ₗ[k] k) := {
    toFun := fun b => chargeLin (T b) ∘ₗ T
    map_add' := by
      intro b c; ext a
      change charge (T a) (T _) = charge (T a) (T _) + charge (T a) (T _)
      simp only [map_add, charge, LinearMap.add_comp, LinearMap.comp_add]
      abel
    map_smul' := by
      intro c b; ext a
      change charge (T a) (T _) = c • charge (T a) (T b)
      simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]
    map_one_eq_zero' := by
      ext a
      change charge (T a) (T 1) = 0
      simp [one, charge]
    leibniz' := by
      intro b c; ext a
      change charge (T a) (T (b*c)) = charge (T (a*b)) (T c) + charge (T (a*c)) (T b)
      have refl A : FiniteRank (A-A : M →ₗ[k] M) := by rw [sub_self]; exact FiniteRank.zero
      rw [charge_congr (refl _) (mul b c), charge_congr (mul a b) (refl _),
        mul_comm a c, charge_congr (mul c a) (refl _)]
      simp only [charge, LinearMap.comp_assoc]; abel
  }
  refine ⟨LinearMap.applyₗ 1 ∘ₗ (d.liftKaehlerDifferential.restrictScalars k), fun a b => ?_⟩
  change (d.liftKaehlerDifferential (a • KaehlerDifferential.D k F b)) 1 = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change charge (T (1 * a)) (T b) = _
  rw [one_mul]

theorem charge_surj (A B : M →ₗ[k] M) (h : B ∘ₗ A = LinearMap.id)
    [FiniteDimensional k (LinearMap.ker B)] :
    charge A B = Module.finrank k (LinearMap.ker B) := by
  rw [charge, h, ← map_sub]
  let K := LinearMap.ker B
  let p := LinearMap.codRestrict K (LinearMap.id - A ∘ₗ B) (by
    intro x
    change B (x - A (B x)) = 0
    rw [map_sub, ← LinearMap.comp_apply B A, h, LinearMap.id_apply, sub_self])
  change tr (K.subtype ∘ₗ p) = _
  have hp (x : K) : p (K.subtype x) = x := by
    apply Subtype.ext
    change x.val - A (B x.val) = _
    rw [show B x.val = 0 from x.property, map_zero, sub_zero]
  rw [tr_via (Module.finBasis k K)]
  simp only [hp, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

/-- The data and properties we use of each local ring on an integral projective curve. -/
structure Local (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra k R]
  j : R →ₐ[k] F
  inj : Function.Injective j
  den (x : F) : ∃ s : R, s ≠ 0 ∧ j s * x ∈ Set.range j
  fin (s : R) (h : s ≠ 0) : FiniteDimensional k (R ⧸ Ideal.span {s})

attribute [instance] Local.commRing Local.algebra

namespace Local

variable (L : Local k F)

abbrev Q := F ⧸ LinearMap.range L.j.toLinearMap

def q : F →ₗ[k] L.Q := Submodule.mkQ _

theorem q_zero (x : F) : L.q x = 0 ↔ x ∈ Set.range L.j := (Submodule.Quotient.mk_eq_zero _)

def lift : L.Q →ₗ[k] F :=
  (L.q.exists_rightInverse_of_surjective (by simp [q])).choose

theorem lift_spec (x) : L.q (L.lift x) = x :=
  DFunLike.congr_fun ((L.q.exists_rightInverse_of_surjective (by simp [q])).choose_spec) x

/-- Operators on principal parts: choose an arbitrary linear lift,
multiply and then project. -/
def T : F →ₗ[k] L.Q →ₗ[k] L.Q where
  toFun f := L.q ∘ₗ LinearMap.mulLeft k f ∘ₗ L.lift
  map_add' := by intro f g; ext; simp [add_mul]
  map_smul' := by intro c f; ext; simp

theorem T_apply (f : F) (x) : L.T f x = L.q (f * L.lift x) := rfl

theorem T_one : L.T 1 = LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [T_apply, one_mul, lift_spec, LinearMap.id_apply]

theorem T_q (s : L.R) (x : F) :
    L.T (L.j s) (L.q x) = L.q (L.j s * x) := by
  obtain ⟨y, hy⟩ := (L.q_zero (L.lift (L.q x) - x)).mp (by rw [map_sub, lift_spec, sub_self])
  rw [T_apply, ← sub_eq_zero, ← map_sub, ← mul_sub, ← hy, ← map_mul]
  exact (L.q_zero _).mpr ⟨_, rfl⟩

theorem T_mul (s : L.R) (x : F) :
    L.T (L.j s) ∘ₗ L.T x = L.T (L.j s * x) := by
  apply LinearMap.ext; intro y
  rw [LinearMap.comp_apply, T_apply L x, T_q, T_apply, mul_assoc]

theorem ker_T (s : L.R) (h : s ≠ 0) :
    Nonempty ((L.R ⧸ Ideal.span {s}) ≃ₗ[k] LinearMap.ker (L.T (L.j s))) := by
  have ne : L.j s ≠ 0 := (map_ne_zero_iff _ L.inj).mpr h
  let K := LinearMap.ker (L.T (L.j s))
  let f : L.R →ₗ[k] K := LinearMap.codRestrict _
    (L.q ∘ₗ LinearMap.mulLeft k (L.j s)⁻¹ ∘ₗ L.j.toLinearMap) (by
      intro x
      change L.T (L.j s) (L.q ((L.j s)⁻¹ * L.j x)) = 0
      rw [T_q, mul_inv_cancel_left₀ ne]
      exact (L.q_zero _).mpr ⟨_, rfl⟩)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y, e⟩ := (L.q_zero (L.j s * L.lift x)).mp (by
      rw [← T_q, lift_spec]; exact x.property)
    refine ⟨y, Subtype.ext ?_⟩
    change L.q ((L.j s)⁻¹ * L.j y) = _
    rw [e, inv_mul_cancel_left₀ ne, lift_spec]
  let I := (Ideal.span {s}).restrictScalars k
  have e : I = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change x ∈ Ideal.span {s} ↔ L.q ((L.j s)⁻¹ * L.j x) = 0
    rw [Ideal.mem_span_singleton, q_zero]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_mul, inv_mul_cancel_left₀ ne]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, L.inj (by rw [map_mul, hy, mul_inv_cancel_left₀ ne])⟩
  change Nonempty ((L.R ⧸ I) ≃ₗ[k] _)
  rw [e]
  exact ⟨f.quotKerEquivOfSurjective surj⟩

theorem finite_ker (s : L.R) (h : s ≠ 0) :
    FiniteDimensional k (LinearMap.ker (L.T (L.j s))) := by
  have := L.fin s h
  exact Module.Finite.equiv (L.ker_T s h).some

theorem defect_q (a : F) :
    FiniteRank (L.T a ∘ₗ L.q - L.q ∘ₗ LinearMap.mulLeft k a) := by
  obtain ⟨s, h, t, e⟩ := L.den a
  have := L.finite_ker s h
  apply FiniteRank.of_range_le (W := LinearMap.ker (L.T (L.j s)))
  rintro _ ⟨x, rfl⟩
  change L.T (L.j s) (L.T a (L.q x) - L.q (a * x)) = 0
  rw [map_sub, T_q, ← LinearMap.comp_apply, T_mul, ← mul_assoc, ← e, T_q, sub_self]

theorem defect (a b : F) :
    FiniteRank (L.T (a*b) - L.T a ∘ₗ L.T b) := by
  obtain ⟨s, h, t, e⟩ := L.den a
  have := L.finite_ker s h
  apply FiniteRank.of_range_le (W := LinearMap.ker (L.T (L.j s)))
  rw [LinearMap.range_le_ker_iff, LinearMap.comp_sub, T_mul, ← LinearMap.comp_assoc,
    T_mul, ← mul_assoc, ← e, T_mul, sub_self]

def res : Ω[F⁄k] →ₗ[k] k := (residue_exists L.T L.T_one L.defect).choose

theorem res_apply (a b) :
    L.res (a • KaehlerDifferential.D k F b) = charge (L.T a) (L.T b) :=
  (residue_exists L.T L.T_one L.defect).choose_spec a b

theorem res_of_regular {a b : F} (ha : a ∈ Set.range L.j) (hb : b ∈ Set.range L.j) :
    L.res (a • KaehlerDifferential.D k F b) = 0 := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rw [res_apply, charge, T_mul, T_mul, mul_comm, sub_self]

theorem res_dlog (s : L.R) (h : s ≠ 0) :
    L.res ((L.j s)⁻¹ • KaehlerDifferential.D k F (L.j s)) =
      Module.finrank k (L.R ⧸ Ideal.span {s}) := by
  have := L.finite_ker s h
  have ne : L.j s ≠ 0 := (map_ne_zero_iff _ L.inj).mpr h
  rw [res_apply, charge_surj, (L.ker_T s h).some.finrank_eq]
  rw [T_mul, mul_inv_cancel₀ ne, T_one]

end Local

section Family

open Filter
open scoped Classical

variable {I : Type} (L : I → Local k F)
variable (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j)

def Parts := Π₀ i, (L i).Q
  deriving AddCommGroup, Module k

def pp (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j) : F →ₗ[k] Parts L where
  toFun a := ⟨fun i => (L i).q a, by
    have h : {i | (L i).q a ≠ 0}.Finite :=
      (cof a).mono fun i hi => ((L i).q_zero _).mpr hi
    exact Trunc.mk ⟨h.toFinset.val, fun i =>
      ((em ((L i).q a = 0)).imp id fun hi => h.mem_toFinset.mpr hi).symm⟩⟩
  map_add' a b := DFinsupp.ext fun i => map_add (L i).q a b
  map_smul' c a := DFinsupp.ext fun i => map_smul (L i).q c a

def proj (i : I) : Parts L →ₗ[k] (L i).Q := DFinsupp.lapply i
def inPart (i : I) : (L i).Q →ₗ[k] Parts L := DFinsupp.lsingle (R := k) (M := fun i => (L i).Q) i

theorem parts_ext {x y : Parts L} (h : ∀ i, proj L i x = proj L i y) : x = y :=
  DFinsupp.ext h

theorem proj_finite (x : Parts L) : ∀ᶠ i in cofinite, proj L i x = 0 := by
  let d : Π₀ i, (L i).Q := x
  exact show {i | d i ≠ 0}.Finite from
    d.support.finite_toSet.subset fun i hi => DFinsupp.mem_support_iff.mpr hi

private theorem blocks (s : Finset I) (f : M →ₗ[k] Parts L)
    (g : ∀ i, M →ₗ[k] (L i).Q)
    (hf : ∀ i x, proj L i (f x) = g i x)
    (hs : ∀ i ∉ s, g i = 0) :
    f = ∑ i ∈ s, inPart L i ∘ₗ g i := by
  apply LinearMap.ext
  intro x
  apply parts_ext
  intro i
  rw [hf, LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
  · symm; exact DFinsupp.single_eq_same (β := fun i => (L i).Q) (i := i)
  · intro j _ ne; exact DFinsupp.single_eq_of_ne ne.symm
  · intro hi; rw [hs i hi, LinearMap.comp_zero, LinearMap.zero_apply, map_zero]

def allT (a : F) : Parts L →ₗ[k] Parts L :=
  DFinsupp.mapRange.linearMap fun i => (L i).T a

private theorem all_defect (a : F) :
    FiniteRank (allT L a ∘ₗ pp L cof - pp L cof ∘ₗ LinearMap.mulLeft k a) := by
  have h : {i | a ∉ Set.range (L i).j}.Finite := cof a
  rw [blocks L h.toFinset
    (allT L a ∘ₗ pp L cof - pp L cof ∘ₗ LinearMap.mulLeft k a)
    (fun i => (L i).T a ∘ₗ (L i).q - (L i).q ∘ₗ LinearMap.mulLeft k a)
    (fun _ _ => rfl)]
  · exact FiniteRank.sum _ _ fun i => ((L i).defect_q a).post _
  · intro i hi
    obtain ⟨s, rfl⟩ : a ∈ Set.range (L i).j := by simpa using hi
    rw [sub_eq_zero]; exact LinearMap.ext ((L i).T_q s)

private theorem sum_charge (a b : F) (s : Finset I)
    (good : ∀ i ∉ s, a ∈ Set.range (L i).j ∧ b ∈ Set.range (L i).j) :
    charge (allT L a) (allT L b) =
      ∑ i ∈ s, (L i).res (a • KaehlerDifferential.D k F b) := by
  let d i := (L i).T b ∘ₗ (L i).T a - (L i).T a ∘ₗ (L i).T b
  have fd i : FiniteRank (d i) := by
    have := ((L i).defect a b).sub ((L i).defect b a)
    rw [mul_comm a b, sub_sub_sub_cancel_left] at this; exact this
  rw [charge, ← map_sub,
    blocks L s (allT L b ∘ₗ allT L a - allT L a ∘ₗ allT L b)
      (fun i => d i ∘ₗ proj L i) (fun _ _ => rfl), map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Local.res_apply, charge, ← map_sub,
      ← tr_cyclic ((fd i).pre (proj L i)), LinearMap.comp_assoc]
    have : proj L i ∘ₗ inPart L i = LinearMap.id :=
      LinearMap.ext fun x => DFinsupp.single_eq_same (β := fun i => (L i).Q) (i := i)
    rw [this, LinearMap.comp_id]
  · intro i hi
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := good i hi
    simp only [d, Local.T_mul, mul_comm, sub_self, LinearMap.zero_comp]

variable [FiniteDimensional k (LinearMap.ker (pp L cof))]
  [FiniteDimensional k (Parts L ⧸ LinearMap.range (pp L cof))]

include cof

private theorem sum_res_basic (a b : F) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res (a • KaehlerDifferential.D k F b) = 0 := by
  have h : {i | ¬(a ∈ Set.range (L i).j ∧ b ∈ Set.range (L i).j)}.Finite :=
    (cof a).and (cof b)
  filter_upwards [eventually_ge_atTop h.toFinset] with s hs
  rw [← sum_charge]
  · exact charge_zero _ _ _ _ (pp L cof) (all_defect L cof a) (all_defect L cof b)
      (LinearMap.ext fun x => mul_left_comm a b x)
  · exact fun i hi => by_contradiction fun hn => hi (hs (h.mem_toFinset.mpr hn))

theorem residue_theorem (ω : Ω[F⁄k]) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res ω = 0 := by
  suffices ∀ a : F, ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res (a • ω) = 0 by
    simpa using this 1
  have hw : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨b, rfl⟩ := h
    exact fun a => sum_res_basic L cof a b
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    filter_upwards [hx a, hy a] with s hp hq
    simp only [smul_add, map_add, Finset.sum_add_distrib, hp, hq, add_zero]
  | smul b x _ h =>
    intro a
    simpa only [← mul_smul] using h (a*b)

end Family

end OAI.NumberTheory.Vojta.Geometry.PicOne44Finite
end

/- StalkwiseGluing.lean; original SHA256 d0f37acee39f061c487d5cd1db2d1e7a264ca6eb8f6973719ab6e76d75f2ffed -/
/-!
# Gluing discontinuous stalkwise data

Local assignments of arbitrary raw sections, agreeing modulo regular ones,
have a gluing obstruction in H¹. This will be used for principal parts
on curves and for Chern classes.

-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.PicOne44Finite

open Filter Topology OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X]
variable (A : AbSh.{0, 0} (TopSite X))
open Site

private theorem germ_iff {B : (TopSite X).pt → Type}
    (s t : ∀ x, B x) (x : X) :
    G.global s x = G.global t x ↔ ∀ᶠ y in 𝓝 x, s y = t y := by
  constructor
  · let hx : (TopSite X).ptOver (⊤ : TopologicalSpace.Opens X) x := ⟨trivial⟩
    rw [G.global_eq_germ s hx, G.global_eq_germ t hx, G.germ_eq_iff]
    rintro ⟨(W : TopologicalSpace.Opens X), z, _, _, _, _, h⟩
    filter_upwards [W.isOpen.mem_nhds z.down] with y hy using h y ⟨hy⟩
  · intro e
    obtain ⟨U, sU, oU, hx⟩ := mem_nhds_iff.mp e
    let hx' : (TopSite X).ptOver (⟨U, oU⟩ : TopologicalSpace.Opens X) x := ⟨hx⟩
    rw [G.global_eq_germ s hx', G.global_eq_germ t hx']
    exact G.germ_congr fun _ h => sU h.down

private theorem delta_zero (s : A.D0) (x : X) :
    A.δ0 s x = 0 ↔ A.sheets.RegAt x s := by
  rw [AbSh.δ0_apply, sub_eq_zero]
  have co (t : A.D0) (ht : A.sheets.RegAt x t) :
      A.sheets.coact x (t x) = G.global t x := by
    obtain ⟨U, hx, g⟩ := ht
    rw [G.global_eq_germ t (⟨hx⟩ : (TopSite X).ptOver U x)]
    exact A.sheets.coact_good g _
  refine ⟨?_, fun h => (co s h).symm⟩
  intro e
  obtain ⟨t, ht, eq⟩ := A.sheets.exists_regAt (s x)
  refine ht.congr ((germ_iff t s x).mp ?_)
  rw [e, ← co t ht, eq]

/-- Coherence condition on a family of raw sections (not related to
the coherent sheaf property). -/
def Coherent (s : X → A.D0) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, A.sheets.RegAt y (s x - s y)

def cocycle (s : X → A.D0) : A.D1 := fun x => A.δ0 (s x) x

def ob (s : X → A.D0) : A.H 1 := A.clLow (cocycle A s)

variable {A} {s t : X → A.D0}

theorem Coherent.closed (h : Coherent A s) : A.δ1 (cocycle A s) = 0 := by
  funext x
  have g : G.global (cocycle A s) x = G.global (A.δ0 (s x)) x := by
    rw [germ_iff]
    filter_upwards [h x] with y hy
    rw [← delta_zero, map_sub, Pi.sub_apply, sub_eq_zero] at hy
    exact hy.symm
  rw [AbSh.δ1_apply, g]
  have := congrFun (A.δ1_δ0 (s x)) x
  rw [AbSh.δ1_apply] at this; exact this

theorem Coherent.ob_zero (h : Coherent A s) :
    ob A s = 0 ↔ ∃ w, ∀ x, A.sheets.RegAt x (s x - w) := by
  rw [ob, AbSh.clLow_eq_zero h.closed]
  refine exists_congr fun w => ?_
  rw [eq_comm, funext_iff]
  refine forall_congr' fun x => ?_
  rw [← delta_zero, map_sub, Pi.sub_apply, sub_eq_zero]
  rfl

theorem Coherent.add (h : Coherent A s) (g : Coherent A t) :
    Coherent A (s + t) := by
  intro x
  filter_upwards [h x, g x] with y hy gy
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact hy.add gy

theorem Coherent.ob_add (h : Coherent A s) (g : Coherent A t) :
    ob A (s + t) = ob A s + ob A t := by
  have e : cocycle A (s + t) = cocycle A s + cocycle A t := by
    funext x; simp [cocycle]
  rw [ob, e, AbSh.clLow_add h.closed g.closed]
  rfl

variable {k : Type} [Field k] [A.Scalar k]

theorem Coherent.smul (h : Coherent A s) (a : k) : Coherent A (a • s) := by
  intro x
  filter_upwards [h x] with y hy
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact (A.smulMap a).map.regAt hy

theorem Coherent.ob_smul (h : Coherent A s) (a : k) :
    ob A (a • s) = a • ob A s := by
  have e : cocycle A (a • s) = (A.smulMap a).d1 (cocycle A s) := by
    funext x
    exact congrFun ((A.smulMap a).δ0_d0 (s x)) x
  rw [ob, e, ← (A.smulMap a).H_clLow h.closed, AbSh.smulMap_H]
  rfl

theorem coherence_relation (A : AbSh.{0, 0} (TopSite X)) [A.Scalar k]
    {I : Type*} (v : I → X → A.D0) (h : ∀ i, Coherent A (v i))
    (t : Finset I) (c : I → k) (rel : ∑ i ∈ t, c i • ob A (v i) = 0) :
    ∃ w, ∀ x, A.sheets.RegAt x ((∑ i ∈ t, c i • v i x) - w) := by
  classical
  have H (u : Finset I) :
      Coherent A (∑ i ∈ u, c i • v i) ∧
        ob A (∑ i ∈ u, c i • v i) = ∑ i ∈ u, c i • ob A (v i) := by
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have z : Coherent A 0 := fun x => .of_forall fun _ => by
        rw [Pi.zero_apply, Pi.zero_apply, sub_self]
        exact A.sheets.regAt_zero _
      refine ⟨z, z.ob_zero.mpr ⟨0, fun x => ?_⟩⟩
      rw [Pi.zero_apply, sub_self]; exact A.sheets.regAt_zero x
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have g := (h i).smul (c i)
      rw [g.ob_add ih.1, (h i).ob_smul, ih.2]
      exact ⟨g.add ih.1, rfl⟩
  simpa only [Finset.sum_apply, Pi.smul_apply] using
    (H t).1.ob_zero.mp ((H t).2.trans rel)

/-- Independence modulo coboundaries implies a finite family. -/
theorem finite_of_independent {R : RingSh.{0, 0} (TopSite X)} (M : ModSh.{0, 0, 0} R)
    (α : k →+* R.Sections)
    (fin : letI := M.scalar α; FiniteDimensional k (M.H 1))
    {I : Type*} (v : I → X → M.Raw)
    (coh : ∀ i x, ∀ᶠ y in 𝓝 x, M.RegAt y (v i x - v i y))
    (test : ∀ (t : Finset I) (c : I → k) (w : M.Raw),
      (∀ x, M.RegAt x ((∑ i ∈ t, (fun y => α (c i) y ()) • v i x) - w)) → ∀ i ∈ t, c i = 0) :
    Finite I := by
  let := M.scalar α
  have : FiniteDimensional k (M.H 1) := fin
  suffices h : LinearIndependent k (fun i => ob M.ab (v i)) from h.finite
  rw [linearIndependent_iff']
  intro t c rel
  obtain ⟨w, hw⟩ := coherence_relation M.ab v coh t c rel
  exact test t c w hw

end OAI.NumberTheory.Vojta.Geometry.PicOne44Finite
end

/- CurveResidues.lean; original SHA256 68dd3d0628646049a80e4651c2e73dea3bfbe16bc100a9d85ea5127d370b4e13 -/
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.PicOne44Finite

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped ENat

structure Curve (k : Type) [Field k] where
  C : Scheme.{0}
  [integral : IsIntegral C]
  π : C ⟶ Sp k
  [projective : IsProjective π]
  dim : topologicalKrullDim C = 1

namespace Curve

attribute [instance] integral projective

variable {k : Type} [Field k] (X : Curve k)

scoped instance : Algebra k X.C.Fn := X.π.spFn.toAlgebra
scoped instance (x : X.C) : Algebra k (X.C.Os x) := (X.π.spOs x).toAlgebra

local instance : IsProper X.π := IsProjective.isProper _
local instance : AlgebraicGeometry.IsNoetherian X.C := isNoetherian_of_finiteType X.π

theorem height {x : X.C} (hx : x ≠ genericPoint X.C) : Order.height x = 0 := by
  have h : x < genericPoint X.C := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes x, fun e => hx
      (Specializes.antisymm e (genericPoint_specializes x)).eq⟩
  have h' := Order.height_strictMono h (X.π.height_lt_top _)
  have l : Order.height (genericPoint X.C) ≤ 1 :=
    WithBot.coe_le_coe.mp ((Scheme.height_le_dim _).trans_eq X.dim)
  simpa using h'.trans_le l

theorem closed {x : X.C} (hx : x ≠ genericPoint X.C) : IsClosed {x} := by
  have h := Order.height_eq_zero.mp (X.height hx)
  refine isClosed_of_closure_subset fun y hy => ?_
  have : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm this (h this)).eq.symm

theorem nhds_generic : cofinite ≤ 𝓝 (genericPoint X.C) := by
  intro s hs
  obtain ⟨u, sub, op, hu⟩ := mem_nhds_iff.mp hs
  apply mem_of_superset _ sub
  obtain ⟨S, fin, cl, irr, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  change uᶜ.Finite
  rw [eq]
  refine fin.sUnion fun t ht => ?_
  have g := (irr t ht).isGenericPoint_genericPoint (cl t ht)
  rw [← g.def, (X.closed _).closure_eq]
  · exact Set.finite_singleton _
  · intro e
    exact (show genericPoint X.C ∈ uᶜ from by rw [eq, ← e]; exact ⟨t, ht, g.mem⟩) hu

theorem near (P : X.C → Prop) (h : ∀ᶠ y in cofinite, P y)
    (hη : P (genericPoint X.C)) (x : X.C) :
    ∀ᶠ y in 𝓝 x, x ≠ y → P y := by
  have hf : {y | ¬ (x ≠ y → P y)}.Finite :=
    h.mono fun y hy _ => hy
  have hc : IsClosed {y | ¬ (x ≠ y → P y)} := by
    simpa only [Set.biUnion_of_singleton] using hf.isClosed_biUnion
      (fun y hy => X.closed (x := y) (by rintro rfl; exact hy fun _ => hη))
  exact mem_of_superset (hc.isOpen_compl.mem_nhds (by simp)) fun _ h => not_not.mp h

variable [IsAlgClosed k]
open IsLocalRing

private theorem length_eq (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    Module.length k (X.C.Os x ⧸ Ideal.span {s}) =
      Module.length (X.C.Os x) (X.C.Os x ⧸ Ideal.span {s}) := by
  rw [length_restrictScalars k (X.C.Os x)]
  by_cases hx : x = genericPoint X.C
  · subst x
    have h : IsUnit s := show @IsUnit X.C.Fn _ s from isUnit_iff_ne_zero.mpr hs
    rw [Ideal.span_singleton_eq_top.mpr h, Module.length_eq_zero, zero_mul]
  let R := ResidueField (X.C.Os x)
  have hh := X.height hx
  rw [X.π.height_eq_trdeg, Scheme.ptRes_def, Scheme.pt.pt_map,
    X.π.pt_ptOs_sp, Sp.toRingHom_map, Sp.toRingHom_pt] at hh
  change (algebraMap k R).trdegENat = 0 at hh
  rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at hh
  have : Algebra.IsAlgebraic k R := trdeg_eq_zero_iff.mp hh
  have surj : Function.Surjective (algebraMap k R) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have eq : Module.length (ResidueField k) R = 1 :=
    (Module.length_eq_of_surjective (residue_surjective (R := k))).symm.trans
      ((Module.length_eq_of_surjective surj).trans (Module.length_eq_one _ _))
  rw [eq, mul_one]

theorem fin (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    FiniteDimensional k (X.C.Os x ⧸ Ideal.span {s}) := by
  have : Ring.KrullDimLE 1 (X.C.Os x) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one]
    exact ((ringKrullDim_stalk_eq_coheight x).le.trans
      (Scheme.coheight_le_dim x)).trans_eq X.dim
  have h : IsFiniteLength k (X.C.Os x ⧸ Ideal.span {s}) := by
    rw [← Module.length_ne_top_iff, X.length_eq x s hs, Module.length_ne_top_iff]
    exact isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero hs)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  infer_instance

def loc (x : X.C) : Local k X.C.Fn where
  R := X.C.Os x
  j := { X.C.toFn x with commutes' := X.π.toFn_spOs x }
  inj := X.C.toFn_injective x
  den a := by
    obtain ⟨⟨t, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (X.C.Os x)) a
    refine ⟨s, nonZeroDivisors.ne_zero s.property, t, ?_⟩
    rw [mul_comm]; exact e.symm
  fin := X.fin x

private theorem reg (x : X.C) (a : X.C.Fn) :
    (1 : X.C.Line).Regular x a ↔ a ∈ Set.range (X.loc x).j :=
  regular_one

theorem cof (a : X.C.Fn) :
    ∀ᶠ x in cofinite, a ∈ Set.range (X.loc x).j :=
  X.nhds_generic ((regular_genericPoint 1 a).eventually.mono fun x hx => (X.reg x a).mp hx)

/-- Diagonal map to direct sum of spaces of principal parts. -/
def diag := pp X.loc X.cof

local notation "O" => (1 : X.C.Line)

theorem ker : FiniteDimensional k (LinearMap.ker X.diag) := by
  let g : S X.π (O).toMod →ₗ[k] X.C.Fn := {
    toFun := fun (s : (O).toMod.Sections) => s _ ()
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  have := finite_S X.π (O).fp
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range g) ?_
  intro a ha
  obtain ⟨s, hs, e⟩ : ∃ s, (O).Reg s ∧ X.C.atGen s = a := by
    rw [← regular_everywhere_iff]
    intro x
    rw [X.reg, ← Local.q_zero]
    change proj X.loc x (X.diag a) = _
    rw [LinearMap.mem_ker.mp ha, map_zero]
  exact ⟨(O).sectionOfReg s hs, e⟩

private def val (p : Parts X.loc) (x : X.C) : X.C.Raw :=
  (O).extendFn ((X.loc x).lift (proj X.loc x p))

private theorem val_coh (p : Parts X.loc) (x : X.C) :
    ∀ᶠ y in 𝓝 x, (O).RegAt y (X.val p x - X.val p y) := by
  let a y := (X.loc y).lift (proj X.loc y p)
  have h : ∀ᶠ y in cofinite, (O).Regular y (a x) ∧ (O).Regular y (a y) := by
    filter_upwards [X.cof (a x), proj_finite _ p] with y h e
    rw [X.reg, X.reg]
    refine ⟨h, 0, ?_⟩
    dsimp [a]; rw [e, map_zero, map_zero]
  filter_upwards [X.near _ h ⟨regular_genericPoint .., regular_genericPoint ..⟩ x] with y hy
  by_cases e : x = y
  · rw [e, sub_self]; exact (O).regAt_zero _
  · exact (hy e).1.regAt_extendFn.sub (hy e).2.regAt_extendFn

theorem coker : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range X.diag) := by
  let W := LinearMap.range X.diag
  let I := Module.Free.ChooseBasisIndex k (Parts X.loc ⧸ W)
  let b : Module.Basis I k _ := Module.Free.chooseBasis k (Parts X.loc ⧸ W)
  choose p hp using fun i => W.mkQ_surjective (b i)
  suffices Finite I from Module.Finite.of_basis b
  refine finite_of_independent (O).toMod X.π.spSections
    (by let := (O).toMod.scalar X.π.spSections; exact (QC.finite_projective X.π (O).fp).finite 1)
    (fun i => X.val (p i)) (fun i => X.val_coh (p i)) ?_
  intro t c w hw
  refine linearIndependent_iff'.mp b.linearIndependent t c ?_
  have he : ∑ i ∈ t, c i • p i ∈ W := by
    refine ⟨X.C.atGen w, ?_⟩
    symm; apply parts_ext; intro x
    have h : (O).RegAt x
        ((∑ i ∈ t, X.π.spCoord (c i) * X.val (p i) x) - (show X.C.Raw from w)) := hw x
    have z := h.regular
    rw [X.reg, ← Local.q_zero, map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    rw [map_smul, map_mul, val, atGen_extendFn]
    change _ = (X.loc x).q (c i • _)
    rw [map_smul, Local.lift_spec]
  simpa only [map_sum, map_smul, hp] using
    (show W.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero W).mpr he)

abbrev Forms := Ω[X.C.Fn⁄k]

def res (x : X.C) : X.Forms →ₗ[k] k := (X.loc x).res

theorem residue (ω : X.Forms) :
    ∀ᶠ s : Finset X.C in atTop, ∑ x ∈ s, X.res x ω = 0 := by
  have : FiniteDimensional k (LinearMap.ker (pp X.loc X.cof)) := X.ker
  have : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range (pp X.loc X.cof)) := X.coker
  exact residue_theorem X.loc X.cof ω

def dlog (a : X.C.Fn) : X.Forms := a⁻¹ • KaehlerDifferential.D k X.C.Fn a

omit [IsAlgClosed k] in
theorem dlog_mul {a b : X.C.Fn} (ha : a ≠ 0) (hb : b ≠ 0) :
    X.dlog (a*b) = X.dlog a + X.dlog b := by
  unfold dlog
  rw [Derivation.leibniz, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ ha, mul_comm b⁻¹, inv_mul_cancel_right₀ hb, add_comm]

/-- Local contribution for a formula for the degree. It uses the raw
bundle presentation (via the coefficient relating generic and local
frames); the change vs computing with a section comes from residues
of a global rational differential and adds up to zero. -/
def weight (L : X.C.Line) (x : X.C) : k :=
  X.res x (X.dlog (L.coeff x))

theorem weight_reg {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hx : s x ≠ 0) :
    X.weight L x + X.res x (X.dlog (X.C.atGen s)) = (Numerical.vanishing s x).toNat := by
  have hn := (map_ne_zero_iff _ (X.C.toFn_injective x)).mpr hx
  rw [hs.toFn] at hn
  have := X.fin x _ hx
  rw [weight, ← map_add,
    ← X.dlog_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    ← hs.toFn, Numerical.vanishing, ← X.length_eq x _ hx, Module.length_eq_finrank,
    ENat.toNat_natCast]
  exact (X.loc x).res_dlog _ hx

theorem weight_frame {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    X.res x (X.dlog (X.C.atGen s)) = - X.weight L x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, X.weight_reg hs hu.ne_zero,
    (vanishing_eq_zero x).mpr hu, ENat.toNat_zero, Nat.cast_zero]

private theorem weight_eff {L : X.C.Line} {s : X.C.Raw}
    (hs : L.Reg s) (hn : ∀ x, s x ≠ 0) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = Numerical.zeros s := by
  have f := (finiteZeros X.π X.dim.le hs (by
    rintro rfl
    exact hn (genericPoint X.C) rfl)).finite
  filter_upwards [eventually_ge_atTop f.toFinset, X.residue (X.dlog (X.C.atGen s))]
    with t ht e
  rw [Numerical.zeros, finsum_eq_sum_of_support_subset _ (s := t), Nat.cast_sum,
    ← add_zero (∑ x ∈ t, X.weight L x), ← e, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun x _ => X.weight_reg (hs x) (hn x)
  · intro x hx
    apply ht
    refine f.mem_toFinset.mpr fun e => hx ?_
    change (Numerical.vanishing s x).toNat = 0
    rw [e]; rfl

theorem weight_degree (L : X.C.Line) {d : ℤ} (hd : Numerical.IsDegree L d) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = d := by
  obtain ⟨M, s, v, hs, hns, hv, hnv, rfl⟩ := hd
  filter_upwards [X.weight_eff hs hns, X.weight_eff hv hnv] with t es ev
  push_cast
  rw [← es, ← ev, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight, weight, weight, coeff_mul,
    X.dlog_mul (coeff_ne_zero L x) (coeff_ne_zero M x), map_add]

end Curve

end OAI.NumberTheory.Vojta.Geometry.PicOne44Finite
end

/- ChernClasses.lean; original SHA256 419e1964a7d8393339b0c1db99c93cbe6633ec5df69cfe89623e6b8a4f745254 -/
/-!
# Chern classes and numerical equivalence

For each line bundle take `dlog` of local frames, representing a cohomology
class in H¹ of the cotangent sheaf. Any linear relation over the base field
on those classes restricts on each test curve and, taking residues,
yields a relation on degrees. Thus in characteristic zero, classes independent
in N¹ give independent cohomology classes. This proves finite dimensionality
by projectivity and coherence.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.PicOne44Finite

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped OAI.NumberTheory.Vojta.Geometry.PicOne44Finite.Curve

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)

abbrev fam : LogFam (.units (Sp k)) := ⟨.units X, LogSch.unitsMap π⟩
abbrev cot : ModSh X.𝒪 := (fam π).diff.omega
abbrev D (x : X) : Diff (Prelog.units (X.Os x)) := (fam π).diff.stalk x

lemma fp [Smooth π] : (cot π).FP :=
  ((fam π).vb_of_strict (LogSch.unitsMap_strict π) ‹Smooth π›).fp

def d (a : X.Raw) : (cot π).Raw := fun x => (D π x).dx (a x)

lemma d_reg {x : X} {a : X.Raw} (h : X.𝒪.RegAt x a) : (cot π).RegAt x (d π a) :=
  (fam π).diff.map_dx.regAt h

def dl (a : X.Rawˣ) : (cot π).Raw := (a⁻¹ : X.Rawˣ).val • d π a

lemma dl_mul (a b : X.Rawˣ) : dl π (a*b) = dl π a + dl π b := by
  have u : d π (a*b : X.Rawˣ) = a.val • d π b + b.val • d π a :=
    funext fun x => (D π x).dx_mul _ _
  rw [dl, u, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul, mul_one, mul_comm b⁻¹.val, mul_assoc, Units.inv_mul, mul_one,
    add_comm]
  rfl

def fr (L : X.Line) (x : X) := (L.exists_frame x).choose

lemma fr_reg (L : X.Line) (x : X) : L.RegAt x (fr L x) := (L.exists_frame x).choose_spec

def ch (L : X.Line) (x : X) : (cot π).Raw := dl π (fr L x)

lemma ch_coh (L : X.Line) (x : X) :
    ∀ᶠ y in 𝓝 x, (cot π).RegAt y (ch π L x - ch π L y) := by
  filter_upwards [(fr_reg L x).eventually] with y hy
  let u := (fr L y)⁻¹ * fr L x
  have h : X.𝒪.RegAt y u := (fr_reg L y).frame_iff.mp hy
  rw [ch, ch, show fr L x = fr L y * u from (mul_inv_cancel_left ..).symm,
    dl_mul, add_sub_cancel_left]
  exact h.units_inv.smul (d_reg π h)

lemma scalar (y : Sp k) (a : (Sp k).Os y) : ∃ c : k, Sp.raw c y = a := by
  obtain ⟨s, h, e⟩ := (Sp k).𝒪.exists_regAt a
  obtain ⟨c, rfl⟩ := Sp.exists_raw s
    (fun z _ => by rw [Subsingleton.elim z y]; exact (Sp k).regAt_𝒪.mp h)
  exact ⟨c, e⟩

abbrev pre (x : X) := (fam π).π.log.stalk x

lemma strict (x : X) : (pre π x).IsStrict := LogSch.unitsMap_strict π x

@[elab_as_elim]
lemma diff_ind {x : X} {P : cot π x → Prop} (w : cot π x)
    (dx : ∀ a, P ((D π x).dx a))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : X.𝒪 x) a, P a → P (c • a)) :
    P w := by
  obtain ⟨u, rfl⟩ := (Diff.rel_ordinary_bijective (strict π x)).2 w
  refine Diff.triv_induction u ?_ ?_ ?_
  · intro a; rw [Diff.Allows.omegaMap_dx]; exact dx a
  · intro u v hu hv; rw [map_add]; exact add _ _ hu hv
  · intro c u hu; rw [LinearMap.map_smulₛₗ]; exact smul _ _ hu

section Restrict

variable (C : Curve k) (j : C.C ⟶ X)

def ev : X.Raw →+* C.C.Fn := C.C.atGen.comp j.rawMap

def ξ := j (genericPoint C.C)

def bar : X.Os (ξ C j) →+* C.C.Fn := j.mapOs _

variable (hj : j ≫ π = C.π)
include hj

lemma ev_scalar (c : k) :
    ev C j (π.spCoord c) = algebraMap k C.C.Fn c := by
  change C.C.atGen (j.rawMap _) = _
  rw [← j.comp_spCoord, hj]; rfl

lemma lift_exists :
    ∃ u : cot π (ξ C j) →ₛₗ[bar C j] C.Forms,
      ∀ a, u ((D π _).dx a) = KaehlerDifferential.D k _ (bar C j a) := by
  have h : (Diff.rel (pre π (ξ C j))).IsOrd (bar C j)
      (fun a => KaehlerDifferential.D k _ (bar C j a)) := by
    constructor
    · intros; rw [map_add, map_add]
    · intros; rw [map_mul, Derivation.leibniz]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := scalar _ a
      change KaehlerDifferential.D k _ (ev C j (π.spCoord c)) = _
      rw [ev_scalar π C j hj, Derivation.map_algebraMap]
    · intro _ _ _ _ h; exact h.elim
  obtain ⟨τ, hτ⟩ := h.rel_lift (strict π _)
  exact ⟨hτ.lift, hτ.lift_dx⟩

def υ : (cot π).Raw →+ C.Forms where
  toFun w := (lift_exists π C j hj).choose (w _)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

local notation "U" => υ π C j hj

lemma υ_smul (a : X.Raw) (w) : U (a • w) = ev C j a • U w :=
  (lift_exists π C j hj).choose.map_smulₛₗ _ _

lemma υ_d (a : X.Raw) : U (d π a) = KaehlerDifferential.D k _ (ev C j a) :=
  (lift_exists π C j hj).choose_spec _

lemma υ_dl (a : X.Rawˣ) : U (dl π a) = C.dlog (ev C j a) := by
  rw [dl, υ_smul, υ_d, Curve.dlog]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

variable [IsAlgClosed k]

omit hj in
lemma ev_reg {y : C.C} {a} (ha : X.𝒪.RegAt (j y) a) :
    ev C j a ∈ Set.range (C.loc y).j :=
  ⟨_, ((X.regAt_𝒪.mp ha).map j y).toFn⟩

lemma res_υ (y : C.C) (w) (hw : (cot π).RegAt (j y) w) :
    C.res y (U w) = 0 := by
  have rep (m : cot π (j y)) : ∃ v, (cot π).RegAt (j y) v ∧ v (j y) = m ∧
      ∀ a : X.Raw, X.𝒪.RegAt (j y) a → C.res y (U (a • v)) = 0 := by
    induction m using diff_ind with
    | dx b =>
      obtain ⟨s, h, rfl⟩ := X.𝒪.exists_regAt b
      refine ⟨d π s, d_reg π h, rfl, fun a ha => ?_⟩
      rw [υ_smul, υ_d]
      exact (C.loc y).res_of_regular (ev_reg C j ha) (ev_reg C j h)
    | add m n hm hn =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨t, g, rfl, f⟩ := hn
      refine ⟨s+t, h.add g, rfl, fun a ha => ?_⟩
      rw [smul_add, map_add, map_add, e a ha, f a ha, add_zero]
    | smul c m hm =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨b, hb, rfl⟩ := X.𝒪.exists_regAt c
      refine ⟨b • s, hb.smul h, rfl, fun a ha => ?_⟩
      rw [← mul_smul]
      exact e _ (ha.mul hb)
  obtain ⟨v, h, e, hv⟩ := rep (w (j y))
  have sp : ξ C j ⤳ j y := (genericPoint_specializes y).map j.continuous
  have he := (hw.eventuallyEq h e.symm).filter_mono sp
  have : U w = U v := congrArg (lift_exists π C j hj).choose he.self_of_nhds
  rw [this]
  simpa using hv 1 (X.𝒪.regAt_one _)

lemma υ_ch (L : X.Line) (y : C.C) :
    C.res y (U (ch π L (j y))) = - C.weight (j.lineMap L) y := by
  rw [ch, υ_dl]
  apply C.weight_frame ((fr_reg L _).pull j y)
  exact ((fr L _).isUnit.map j.rawMap).map (Pi.evalRingHom _ y)

omit [IsAlgClosed k] in
lemma υ_scalar (c : k) (w) :
    U (π.spCoord c • w) = c • U w := by
  rw [υ_smul, ev_scalar π C j hj, IsScalarTower.algebraMap_smul]

lemma relation (deg : ∀ L : C.C.Line, Numerical.IsDegree L (Numerical.degree L))
    {I : Type*} (L : I → X.Line) (t : Finset I) (c : I → k) (w : (cot π).Raw)
    (hw : ∀ x, (cot π).RegAt x ((∑ i ∈ t, π.spCoord (c i) • ch π (L i) x) - w)) :
    ∑ i ∈ t, c i * Numerical.degree (j.lineMap (L i)) = 0 := by
  let M i := j.lineMap (L i)
  have : ∀ᶠ s : Finset C.C in atTop, ∀ i ∈ t,
      ∑ y ∈ s, C.weight (M i) y = Numerical.degree (M i) :=
    (eventually_all_finset _).mpr fun i _ => C.weight_degree _ (deg _)
  obtain ⟨s, h, e⟩ := (this.and (C.residue (U w))).exists
  calc
    _ = ∑ i ∈ t, ∑ y ∈ s, c i * C.weight (M i) y :=
      Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, h i hi]
    _ = ∑ y ∈ s, - C.res y (U w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have z := res_υ π C j hj y _ (hw _)
      simp only [map_sub, sub_eq_zero, map_sum, υ_scalar, map_smul, υ_ch, smul_neg,
        Finset.sum_neg_distrib] at z
      rw [← z, neg_neg]; rfl
    _ = 0 := by rw [Finset.sum_neg_distrib, e, neg_zero]

end Restrict

variable [IsAlgClosed k] [CharZero k] [IsProjective π] [Smooth π]

include π in
theorem finite_aux (deg : ∀ C : Curve k, ∀ L : C.C.Line, Numerical.IsDegree L (Numerical.degree L)) :
    FiniteDimensional ℝ (NOne X) := by
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent ℝ (Set.range (degrees (X := X)))
  choose L hL using fun i : b => sub i.property
  suffices Finite b by
    rw [NOne, ← sp]
    exact FiniteDimensional.span_of_finite _ (Set.toFinite b)
  let := (cot π).scalar π.spSections
  refine finite_of_independent (cot π) π.spSections
    ((QC.finite_projective π (fp π)).finite 1) (fun i => ch π (L i)) (fun i => ch_coh π _) ?_
  intro t c w hw i hi
  let := (Rat.castHom k).toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => ?_
  suffices (f (c i) : ℝ) = 0 by exact_mod_cast this
  refine linearIndependent_iff'.mp li t (fun j => f (c j)) ?_ i hi
  funext Z
  rw [Finset.sum_apply]
  simp only [← hL, Pi.smul_apply, degrees, smul_eq_mul, Pi.zero_apply]
  have := Z.integral
  have := Z.closed
  have := IsProjective.of_isClosedImmersion Z.i
  let C : Curve k := { C := Z.C, π := Z.i ≫ π, dim := Z.dim }
  let d j := Numerical.degree (Z.i.lineMap (L j))
  have rel : ∑ j ∈ t, c j * d j = 0 :=
    relation π C Z.i rfl (deg C) L t c w hw
  have q : ∑ j ∈ t, f (c j) * d j = 0 := by
    rw [← map_zero f, ← rel, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, mul_comm (c j), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  exact_mod_cast q

end OAI.NumberTheory.Vojta.Geometry.PicOne44Finite
end

/- FiniteDimension.lean; original SHA256 a67310c11dbb3e26712111a1867f919b472582b695a57b8ab7075a2e381f021e -/
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.PicOne44Finite

open AlgebraicGeometry CategoryTheory

theorem nOne_finite {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] [Smooth π] : FiniteDimensional ℝ (NOne X) :=
  finite_aux π fun C => Numerical.degree_spec C.π

end OAI.NumberTheory.Vojta.Geometry.PicOne44Finite
end
