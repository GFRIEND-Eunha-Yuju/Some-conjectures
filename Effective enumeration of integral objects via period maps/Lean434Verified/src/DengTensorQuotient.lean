import DengTensorMonodromy

/-! # Simultaneous matrix reduction for a representation and its tensor power

The coefficient ring and residue homomorphism of §4.3 are shared. The second
finite image is obtained by taking the tensor power of the first, *not* by
applying residual finiteness to two unrelated groups. We invert entries only
for matrices which differ from the identity in the respective representation.
-/

noncomputable section
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.Deng.TensorQuotient
open TensorMonodromy

set_option autoImplicit false

section Matrices
variable (ι : Type) [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]
    {R S : Type} [CommRing R] [CommRing S]

/-- Matrix on ordered tensor coordinates, including the empty tensor power. -/
def matrixPower : Matrix n n R →* Matrix (ι → n) (ι → n) R where
  toFun M := Matrix.of fun p q => ∏ i, M (p i) (q i)
  map_one' := by
    ext p q
    rw [Matrix.of_apply, Matrix.one_apply]
    split
    · subst q
      simp
    · rename_i h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  map_mul' M N := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib

/-- A group homomorphism over the coefficient ring, before passing to a field. -/
def powerGL : (Matrix n n R)ˣ →* (Matrix (ι → n) (ι → n) R)ˣ :=
  Units.map (matrixPower ι)

theorem powerGL_entry (M : (Matrix n n R)ˣ) (p q : ι → n) :
    (powerGL ι M).val p q = ∏ i, M.val (p i) (q i) := rfl

/-- The same construction works for the inclusion of the coefficient ring
and its specialization to the residue field. -/
theorem reduceGL_powerGL (f : R →+* S) (M : (Matrix n n R)ˣ) :
    reduceGL f (powerGL ι M) = powerGL ι (reduceGL f M) := by
  apply Units.ext
  ext p q
  exact map_prod f (fun i => M.val (p i) (q i)) Finset.univ

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Write linear automorphisms in a chosen basis. -/
def coords (b : Module.Basis n ℂ V) : (V ≃ₗ[ℂ] V) ≃* (Matrix n n ℂ)ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).symm.trans
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)

theorem coords_entry (b : Module.Basis n ℂ V) (g : V ≃ₗ[ℂ] V) (i j : n) :
    (coords b g).val i j = b.repr (g (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply b g.toLinearMap i j

/-- Identification with the actual `PiTensorProduct` action, in the tensor basis. -/
theorem coords_representation {G : Type} [Group G] (b : Module.Basis n ℂ V)
    (ρ : G →* (V ≃ₗ[ℂ] V)) (g : G) :
    coords (Basis.piTensorProduct (fun _ : ι => b)) (representation ι ρ g) =
      powerGL ι (coords b (ρ g)) := by
  apply Units.ext
  ext p q
  simp only [coords_entry, Basis.piTensorProduct_apply, representation_tprod,
    Basis.piTensorProduct_repr_tprod_apply, powerGL_entry]

end Matrices

section Integral
variable {G K n : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]

/-- The tests live in the matrix image: an element in the kernel is not a
forbidden matrix. This works even for the trivial tensor representation. -/
private theorem inverse_entries (S : Set (Matrix n n K)ˣ) (hs : S.Finite) :
    ∃ E : Set K, E.Finite ∧ ∀ A : Subalgebra ℤ K, E ⊆ (A : Set K) →
      ∀ M : (Matrix n n A)ˣ, reduceGL A.val.toRingHom M ∈ S →
        reduceGL A.val.toRingHom M ≠ 1 → ∃ i j, IsUnit ((M.val - 1) i j) := by
  obtain ⟨E, hE, chosen⟩ := finite_inverse_entries (MonoidHom.id (Matrix n n K)ˣ)
    Function.injective_id (S \ {1}) hs.sdiff (fun _ h => h.2)
  refine ⟨E, hE, ?_⟩
  intro A inside M hm hn
  obtain ⟨i, j, hi, hinv⟩ := chosen _ ⟨hm, hn⟩
  let b : A := ⟨_, inside hi⟩
  refine ⟨i, j, isUnit_iff_exists_inv'.mpr ⟨b, ?_⟩⟩
  apply Subtype.ext
  change A.val.toRingHom (b * ((M.val - 1) i j)) = A.val.toRingHom 1
  rw [map_mul, map_one]
  have hdiff : A.val.toRingHom ((M.val - 1) i j) =
      ((reduceGL A.val.toRingHom M).val - 1) i j := by
    change A.val.toRingHom.mapMatrix (M.val - 1) i j = _
    rw [map_sub, map_one]
    rfl
  rw [hdiff]
  exact hinv

/-- A single integral lift of the original matrices and one finite residue
field. No tensor data or separation properties are postulated in the model. -/
structure ReductionModel (F : G →* (Matrix n n K)ˣ) where
  A : Subalgebra ℤ K
  fg : A.FG
  L : G →* (Matrix n n A)ˣ
  incl : ∀ g, reduceGL A.val.toRingHom (L g) = F g
  k : Type
  [field : Field k]
  [finite : Finite k]
  f : A →+* k

attribute [instance] ReductionModel.field ReductionModel.finite

namespace ReductionModel
variable {F : G →* (Matrix n n K)ˣ} (D : ReductionModel F) (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The tensor lift uses only products of the original integral entries. -/
def tensorLift := (powerGL ι).comp D.L

theorem tensorLift_incl (g : G) :
    reduceGL D.A.val.toRingHom (D.tensorLift ι g) = powerGL ι (F g) := by
  rw [tensorLift, MonoidHom.comp_apply, reduceGL_powerGL, D.incl]

/-- Original matrices over the finite residue field. -/
def red := (reduceGL D.f).comp D.L

theorem tensorLift_red (g : G) :
    reduceGL D.f (D.tensorLift ι g) = powerGL ι (D.red g) :=
  reduceGL_powerGL ι D.f (D.L g)

/-- Range restriction, as in `Q478.Cover.choose_reduction_quotient`. -/
def base : FiniteImage G := by
  letI := finiteGL (n := n) (K := D.k)
  exact ofHom D.red

/-- The second quotient is the tensor image of exactly the same reduction. -/
def tensor : FiniteImage G := by
  letI := finiteGL (n := ι → n) (K := D.k)
  exact ofHom ((powerGL ι).comp D.red)

theorem base_eq_one (g : G) : D.base.map g = 1 ↔ D.red g = 1 :=
  Subtype.ext_iff

theorem tensor_eq_one (g : G) : (D.tensor ι).map g = 1 ↔ powerGL ι (D.red g) = 1 :=
  Subtype.ext_iff

/-- The two regular actions are related by a surjection on their sheet groups. -/
def project : D.base.carrier →* (D.tensor ι).carrier :=
  ((powerGL ι).comp D.red.range.subtype).codRestrict ((powerGL ι).comp D.red).range (by
    rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩)

theorem project_map (g : G) : D.project ι (D.base.map g) = (D.tensor ι).map g := rfl

theorem project_surjective : Function.Surjective (D.project ι) := by
  intro y
  obtain ⟨g, rfl⟩ := (D.tensor ι).onto y
  exact ⟨D.base.map g, rfl⟩

private theorem incl_injective (A : Subalgebra ℤ K) :
    Function.Injective (reduceGL (n := n) A.val.toRingHom) :=
  Units.map_injective (Matrix.map_injective (fun _ _ h => Subtype.ext h))

theorem base_ker : F.ker ≤ D.base.map.ker := by
  intro g hg
  have hl : D.L g = 1 := incl_injective D.A (by rw [D.incl, map_one]; exact hg)
  apply (D.base_eq_one g).mpr
  rw [red, MonoidHom.comp_apply, hl, map_one]

theorem tensor_ker : ((powerGL ι).comp F).ker ≤ (D.tensor ι).map.ker := by
  intro g hg
  have hl : D.tensorLift ι g = 1 := incl_injective D.A (by
    rw [D.tensorLift_incl, map_one]; exact hg)
  apply (D.tensor_eq_one ι g).mpr
  rw [← D.tensorLift_red, hl, map_one]

end ReductionModel

/-- Separate two independent finite lists with just one coefficient ring
and one reduction. There is no faithfulness hypothesis, even on `F`. -/
theorem simultaneous (ι : Type) [Fintype ι] [DecidableEq ι]
    (F : G →* (Matrix n n K)ˣ) (fg : F.range.FG)
    (S U : Set G) (hS : S.Finite) (hU : U.Finite) :
    ∃ D : ReductionModel F, (∀ g ∈ S, D.base.map g = 1 ↔ F g = 1) ∧
      ∀ g ∈ U, (D.tensor ι).map g = 1 ↔ powerGL ι (F g) = 1 := by
  obtain ⟨B, hB, hb⟩ := (Subgroup.fg_iff _).mp fg
  obtain ⟨E, hE, inv⟩ := inverse_entries _ (hS.image F)
  obtain ⟨J, hJ, invT⟩ := inverse_entries _ (hU.image ((powerGL ι).comp F))
  obtain ⟨A, hA, contains, entries⟩ := finite_coefficient_ring B hb _ (hE.union hJ)
  have inside : ∀ g i j, (F g).val i j ∈ A := fun g => entries _ (hB.symm ▸
    (show F g ∈ F.range from ⟨g, rfl⟩))
  let := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨k, fld, fin, ⟨f⟩⟩ := exists_finite_residue A
  let D : ReductionModel F := ⟨A, hA, liftRepresentation F A inside, fun g =>
    Units.ext (Matrix.ext (liftRepresentation_entry F A inside g)), k, f⟩
  refine ⟨D, ?_, ?_⟩
  · intro g hg
    refine ⟨fun h => ?_, fun h => D.base_ker (show g ∈ F.ker from h)⟩
    by_contra hn
    apply reduceGL_ne_one D.f (D.L g) _ ((D.base_eq_one g).mp h)
    apply inv D.A (fun _ hx => contains (Or.inl hx))
    · rw [D.incl]; exact ⟨g, hg, rfl⟩
    · rwa [D.incl]
  · intro g hg
    refine ⟨fun h => ?_, fun h => D.tensor_ker ι (show g ∈ ((powerGL ι).comp F).ker from h)⟩
    by_contra hn
    have ht := (D.tensor_eq_one ι g).mp h
    rw [← D.tensorLift_red] at ht
    apply reduceGL_ne_one D.f (D.tensorLift ι g) _ ht
    apply invT D.A (fun _ hx => contains (Or.inr hx))
    · rw [D.tensorLift_incl]; exact ⟨g, hg, rfl⟩
    · rwa [D.tensorLift_incl]

end Integral

open PathGeneration PathGeneration.LocalSystem

section Inertia
variable {G H C : Type} [Group G] [Group H] {k : C → ℕ}

private def induced (φ : G →* H) (q : FiniteImage G) (h : φ.ker ≤ q.map.ker) :
    {f : φ.range →* q.carrier // ∀ g, f (φ.rangeRestrict g) = q.map g} := by
  let e := MonoidHom.liftOfSurjective (G₃ := q.carrier) φ.rangeRestrict φ.rangeRestrict_surjective
  let a : {f : G →* q.carrier // φ.rangeRestrict.ker ≤ f.ker} :=
    ⟨q.map, by rw [MonoidHom.ker_rangeRestrict]; exact h⟩
  have he : (e a).comp φ.rangeRestrict = q.map := congrArg Subtype.val (e.symm_apply_apply a)
  exact ⟨e a, DFunLike.congr_fun he⟩

/-- Regard the same sheet group as a quotient of the actual representation
image. This is where the kernel condition, not faithfulness, is used. -/
def onImage (φ : G →* H) (q : FiniteImage G) (h : φ.ker ≤ q.map.ker) :
    FiniteImage φ.range := by
  refine ⟨q.carrier, (induced φ q h).val, ?_⟩
  intro x
  obtain ⟨g, rfl⟩ := q.onto x
  exact ⟨φ.rangeRestrict g, (induced φ q h).property g⟩

theorem onImage_map (φ : G →* H) (q : FiniteImage G) (h : φ.ker ≤ q.map.ker) (g : G) :
    (onImage φ q h).map (φ.rangeRestrict g) = q.map g :=
  (induced φ q h).property g

/-- Inertia measured in the given image. A scalar of finite order, for
example, can have strictly smaller order on the tensor power. -/
structure ImageInertia (φ : G →* H) (T : (c : C) → Fin (k c) → G) (m : ℕ)
    (q : FiniteImage G) : Prop where
  ker : φ.ker ≤ q.map.ker
  preserves : PreservesInertia (fun c i => φ.rangeRestrict (T c i)) m (onImage φ q ker)

variable {φ : G →* H} {T : (c : C) → Fin (k c) → G} {m : ℕ} {q : FiniteImage G}

/-- For every change of path and every sheet, detect all short powers and
*all* powers of a word acting with finite order in this representation. -/
theorem ImageInertia.fixed_iff (h : ImageInertia φ T m q) (c : C) (a : Fin (k c) → ℕ)
    (ha : ∀ i, a i < m) (e : ℕ) (he : e ≤ m ∨ IsOfFinOrder (φ (word (T c) a)))
    (g : G) (x : q.carrier) :
    q.map (g * word (T c) a ^ e * g⁻¹) * x = x ↔ φ (word (T c) a ^ e) = 1 := by
  have hi := h.preserves c a ha
  rw [← map_word] at hi
  have h' : e ≤ m ∨ IsOfFinOrder (φ.rangeRestrict (word (T c) a)) := by
    simp only [← orderOf_ne_zero_iff, ← Subgroup.orderOf_coe] at he ⊢
    exact he
  have hh := hi.fixed_iff h' (φ.rangeRestrict g) x
  rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, onImage_map, Subtype.ext_iff] at hh
  exact hh

/-- A product in the §4.3 list can still act trivially in this image. Test
its power in the image itself, for every conjugating path and every sheet. -/
theorem ImageInertia.product_moves_iff [Fintype C] (h : ImageInertia φ T m q)
    {w : G} (hw : w ∈ boundaryProducts k m T) (e : ℕ)
    (he : e ≤ m ∨ IsOfFinOrder (φ w)) (g : G) (x : q.carrier) :
    q.map (g * w ^ e * g⁻¹) * x ≠ x ↔ φ w ^ e ≠ 1 := by
  obtain ⟨_, c, a, rfl⟩ := (mem_boundaryProducts k m T w).mp hw
  rw [← map_pow]
  exact not_congr (h.fixed_iff c (fun i => (a i).val) (fun i => (a i).isLt) e he g x)

/-- Finite representatives suffice, even if the set of charts is infinite.
Choose the tests before selecting a residue field. Each class uses its own
order, so no uniform torsion bound is assumed. -/
private theorem inertia_tests (φ : G →* H) (T : (c : C) → Fin (k c) → G) (m : ℕ)
    (hc : (classes (fun c i => φ.rangeRestrict (T c i)) m).Finite) :
    ∃ S : Set G, S.Finite ∧ ∀ q : FiniteImage G, φ.ker ≤ q.map.ker →
      (∀ g ∈ S, q.map g = 1 ↔ φ g = 1) → ImageInertia φ T m q := by
  let Z := classes (fun c i => φ.rangeRestrict (T c i)) m
  let : Finite Z := hc.to_subtype
  have rep (z : Z) : ∃ w : G, ConjClasses.mk (φ.rangeRestrict w) = z.val := by
    obtain ⟨⟨c, a⟩, hz⟩ := z.property
    exact ⟨boundaryWord (T c) a,
      (congrArg ConjClasses.mk (map_word φ.rangeRestrict (T c) (fun i => (a i).val))).trans hz⟩
  choose w hw using rep
  let d (z : Z) := max m (orderOf (φ.rangeRestrict (w z))) + 1
  let test (p : Σ z : Z, Fin (d z)) := w p.1 ^ p.2.val
  refine ⟨Set.range test, Set.finite_range _, ?_⟩
  intro q hker avoid
  let r := onImage φ q hker
  have bound (z : Z) : InertiaBound r m (φ.rangeRestrict (w z)) := by
    apply InertiaBound.of_avoid (M := d z) (Nat.lt_succ_of_le (le_max_left _ _))
      (Nat.lt_succ_of_le (le_max_right _ _))
    intro e he hn heq
    rw [← map_pow] at hn heq
    apply hn
    apply Subtype.ext
    exact (avoid _ ⟨⟨z, ⟨e, he⟩⟩, rfl⟩).mp ((onImage_map φ q hker _).symm.trans heq)
  refine ⟨hker, ?_⟩
  intro c a ha
  let z : Z := ⟨ConjClasses.mk (word (fun i => φ.rangeRestrict (T c i)) a),
    ⟨⟨c, fun i => ⟨a i, ha i⟩⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hw z))
  let v := φ.rangeRestrict (w z)
  change MulAut.conj g v = word (fun i => φ.rangeRestrict (T c i)) a at hg
  rw [← hg]
  have eq : r.map (MulAut.conj g v) = MulAut.conj (r.map g) (r.map v) := by
    simp only [MulAut.conj_apply, map_mul, map_inv]
  change InertiaBound r m (MulAut.conj g v)
  simpa only [InertiaBound, ← orderOf_ne_zero_iff, eq, MulEquiv.orderOf_eq] using
    (show InertiaBound r m v from bound z)

end Inertia

section Joint
variable (ι : Type) [Fintype ι] [DecidableEq ι] {n G C : Type} [Fintype n] [DecidableEq n]
    [Group G] {k : C → ℕ} {K : Type} [Field K]

private theorem joint_of_coordinates {H J : Type} [Group H] [Group J]
    (F : G →* (Matrix n n K)ˣ) (fg : F.range.FG) (ρ : G →* H) (σ : G →* J)
    (base : ∀ g, F g = 1 ↔ ρ g = 1) (tensor : ∀ g, powerGL ι (F g) = 1 ↔ σ g = 1)
    (T : (c : C) → Fin (k c) → G) (m : ℕ) (hc : (classes T m).Finite) :
    ∃ D : ReductionModel F, ImageInertia ρ T m D.base ∧ ImageInertia σ T m (D.tensor ι) := by
  obtain ⟨S, hS, b⟩ := inertia_tests ρ T m (classes_map ρ.rangeRestrict hc)
  obtain ⟨U, hU, t⟩ := inertia_tests σ T m (classes_map σ.rangeRestrict hc)
  obtain ⟨D, hb, ht⟩ := simultaneous ι F fg S U hS hU
  refine ⟨D, b D.base ?_ (fun g hg => (hb g hg).trans (base g)),
    t (D.tensor ι) ?_ (fun g hg => (ht g hg).trans (tensor g))⟩
  · exact fun g hg => D.base_ker (show g ∈ F.ker from (base g).mpr hg)
  · exact fun g hg => D.tensor_ker ι
      (show g ∈ ((powerGL ι).comp F).ker from (tensor g).mpr hg)

/-- §4.3 for the original matrices and their tensor matrices over any field.
The two inertia statements refer to the respective images, not to the source. -/
theorem matrix_inertia (F : G →* (Matrix n n K)ˣ) (fg : F.range.FG)
    (T : (c : C) → Fin (k c) → G) (m : ℕ) (hc : (classes T m).Finite) :
    ∃ D : ReductionModel F, ImageInertia F T m D.base ∧
      ImageInertia ((powerGL ι).comp F) T m (D.tensor ι) :=
  joint_of_coordinates ι F fg F ((powerGL ι).comp F) (fun _ => Iff.rfl) (fun _ => Iff.rfl) T m hc

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The complex tensor representation has an integral model in its actual
`PiTensorProduct` basis, obtained by tensoring the original integral lift. -/
theorem tensorLift_coords (b : Module.Basis n ℂ V) (ρ : G →* (V ≃ₗ[ℂ] V))
    (D : ReductionModel ((coords b).toMonoidHom.comp ρ)) (g : G) :
    reduceGL D.A.val.toRingHom (D.tensorLift ι g) =
      coords (Basis.piTensorProduct (fun _ : ι => b)) (representation ι ρ g) := by
  rw [D.tensorLift_incl, coords_representation]
  rfl

/-- Simultaneous inertia for the original action and the actual tensor power.
The quotient on tensors is a quotient of the original one by `ReductionModel.project`. -/
theorem tensor_inertia (b : Module.Basis n ℂ V) (ρ : G →* (V ≃ₗ[ℂ] V))
    (fg : ρ.range.FG) (T : (c : C) → Fin (k c) → G) (m : ℕ) (hc : (classes T m).Finite) :
    ∃ D : ReductionModel ((coords b).toMonoidHom.comp ρ), ImageInertia ρ T m D.base ∧
      ImageInertia (representation ι ρ) T m (D.tensor ι) := by
  have hfg : ((coords b).toMonoidHom.comp ρ).range.FG := by
    obtain ⟨s, hs, fin⟩ := (Subgroup.fg_iff _).mp fg
    rw [MonoidHom.range_comp, ← hs, MonoidHom.map_closure]
    exact (Subgroup.fg_iff _).mpr ⟨_, rfl, fin.image _⟩
  refine joint_of_coordinates ι _ hfg ρ (representation ι ρ)
    (fun _ => (coords b).map_eq_one_iff) ?_ T m hc
  intro g
  change powerGL ι (coords b (ρ g)) = 1 ↔ _
  rw [← coords_representation, MulEquiv.map_eq_one_iff]

open PiTensorProduct in
/-- Finite-chart form of the two tests. On the tensor side, moving a sheet is
exactly witnessed by moving a pure tensor; this need not follow from moving
an original vector. Both tests use the same residue homomorphism. -/
theorem tensor_products [Fintype C] (b : Module.Basis n ℂ V) (ρ : G →* (V ≃ₗ[ℂ] V))
    (fg : ρ.range.FG) (T : (c : C) → Fin (k c) → G) (m : ℕ) :
    ∃ D : ReductionModel ((coords b).toMonoidHom.comp ρ),
      ∀ w ∈ boundaryProducts k m T, ∀ e : ℕ, ∀ g : G,
        ((e ≤ m ∨ IsOfFinOrder (ρ w)) → ∀ x : D.base.carrier,
          D.base.map (g * w ^ e * g⁻¹) * x ≠ x ↔ ρ w ^ e ≠ 1) ∧
        ((e ≤ m ∨ IsOfFinOrder (representation ι ρ w)) → ∀ y : (D.tensor ι).carrier,
          (D.tensor ι).map (g * w ^ e * g⁻¹) * y ≠ y ↔
            ∃ v : ι → V, tprod ℂ (fun i => (ρ w ^ e) (v i)) ≠ tprod ℂ v) := by
  obtain ⟨D, hb, ht⟩ := tensor_inertia ι b ρ fg T m (classes_finite T m)
  refine ⟨D, ?_⟩
  intro w hw e g
  refine ⟨fun he x => hb.product_moves_iff hw e he g x, ?_⟩
  intro he y
  refine (ht.product_moves_iff hw e he g y).trans ?_
  rw [← map_pow, Ne, representation_eq_one_iff, not_forall, map_pow]

end Joint

section Covers
open scoped TensorProduct
variable {G H C : Type} [Group G] [Group H] {k : C → ℕ} {φ : G →* H} {q : FiniteImage G}
    {m : ℕ} {X E E' : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
    {x : X} {p : E → X} {p' : E' → X} {hp : IsCoveringMap p} {hp' : IsCoveringMap p'}
    {σ : FundamentalGroup X x →* G}

/-- For a faithful *original* action the bound holds in the source group. -/
theorem ImageInertia.of_injective {T : (c : C) → Fin (k c) → G}
    (h : ImageInertia φ T m q) (inj : Function.Injective φ) : PreservesInertia T m q := by
  have hi : Function.Injective φ.rangeRestrict := fun _ _ he => inj (congrArg Subtype.val he)
  intro c a ha
  have hw := h.preserves c a ha
  rw [← map_word] at hw
  simp only [InertiaBound, ← orderOf_ne_zero_iff, onImage_map,
    orderOf_injective φ.rangeRestrict hi] at hw ⊢
  exact hw

/-- Geometric formulation on every sheet of a realized quotient. -/
theorem ImageInertia.closed_iff (B : BasedFrame hp σ q)
    (T : (c : C) → Fin (k c) → FundamentalGroup X x)
    (h : ImageInertia φ (fun c i => σ (T c i)) m q)
    (c : C) (a : Fin (k c) → ℕ) (ha : ∀ i, a i < m) (e : ℕ)
    (he : e ≤ m ∨ IsOfFinOrder (φ (σ (word (T c) a)))) (z : p ⁻¹' {x}) :
    ClosedLift hp (word (T c) a ^ e) z ↔ φ (σ (word (T c) a ^ e)) = 1 := by
  obtain ⟨y, rfl⟩ := B.coord.surjective z
  rw [closedLift_iff, B.follow, B.coord.injective.eq_iff, map_pow σ, map_word σ]
  rw [map_word σ] at he
  simpa only [one_mul, inv_one, mul_one] using h.fixed_iff c a ha e he 1 y

/-- The quotient homomorphism induces a surjection of actual based fibres,
equivariant for every loop, including loops outside the bounded tests. -/
theorem ReductionModel.project_fiber {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    {F : G →* (Matrix n n K)ˣ} (D : ReductionModel F) (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : BasedFrame hp σ D.base) (B' : BasedFrame hp' σ (D.tensor ι)) :
    ∃ u : (p ⁻¹' {x}) → (p' ⁻¹' {x}), Function.Surjective u ∧
      ∀ γ z, u (hp.monodromyPerm x γ z) = hp'.monodromyPerm x γ (u z) := by
  refine ⟨B'.coord ∘ D.project ι ∘ B.coord.symm,
    B'.coord.surjective.comp ((D.project_surjective ι).comp B.coord.symm.surjective), ?_⟩
  intro γ z
  obtain ⟨y, rfl⟩ := B.coord.surjective z
  simp only [Function.comp_apply, B.follow, B'.follow, Equiv.symm_apply_apply,
    map_mul, D.project_map]

/-- Complexification does not lose any original route. The real part gives
a left inverse on `1 ⊗ v`; no such assertion is made for tensor powers. -/
theorem complexGL_injective (N : Type) [AddCommGroup N] [Module ℝ N] :
    Function.Injective (complexGL N) := by
  intro g h he
  ext v
  let re : ℂ ⊗[ℝ] N → N := fun z => TensorProduct.lid ℝ N
    (TensorProduct.map Complex.reLm (LinearMap.id : N →ₗ[ℝ] N) z)
  have hv := congrArg (fun a : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] (ℂ ⊗[ℝ] N) => re (a (1 ⊗ₜ[ℝ] v))) he
  simpa [complexGL_tmul, re] using hv

end Covers

section Frame
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames
open Positive.TransportAdapter OrderComparison Resolved TransverseOrders BoundaryDetection
attribute [local instance] discreteGL discreteGL_spec FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (ι : Type) [Fintype ι] [DecidableEq ι] (r : F.Restriction)
    {Y : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {D : Type} {I : D → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)

/-- Two finite étale realizations from one residue field. The based fibres
are related by an equivariant surjection; their closed lifts test the original
route and its tensor action separately. The order exceptions are independent. -/
theorem frame_covers (m : ℕ) :
    ∃ (A : ReductionModel ((coords (Module.finBasis ℂ (FrameSpace F))).toMonoidHom.comp
        (frameGL r))) (B W : SchFT ℂ) (π : B ⟶ P.O) (τ : W ⟶ P.O),
      PreservesInertia (matrices hs he r.monodromy) m A.base ∧
      ImageInertia (representation ι (frameGL r)) (matrices hs he r.monodromy) m (A.tensor ι) ∧
      Realizes r.monodromy A.base π ∧ Realizes r.monodromy (A.tensor ι) τ ∧
      ∃ (hp : IsCoveringMap (π.pt : B.ratPt → P.O.ratPt))
        (ht : IsCoveringMap (τ.pt : W.ratPt → P.O.ratPt))
        (u : (π.pt ⁻¹' {r.o}) → (τ.pt ⁻¹' {r.o})), Function.Surjective u ∧
        (∀ γ z, u (hp.monodromyPerm r.o γ z) = ht.monodromyPerm r.o γ (u z)) ∧
        ∀ d : SliceTuples j I r.o (normalSlice hs he), ∀ a : Fin d.val.1 → ℕ,
          (∀ i, a i < m) → ∀ e : ℕ,
          ((e ≤ m ∨ IsOfFinOrder (r.monodromy (word d.val.2 a))) → ∀ z,
            ClosedLift hp (word d.val.2 a ^ e) z ↔ r.monodromy (word d.val.2 a ^ e) = 1) ∧
          ((e ≤ m ∨ IsOfFinOrder (frameTensor ι r (word d.val.2 a))) → ∀ z,
            ClosedLift ht (word d.val.2 a ^ e) z ↔ frameTensor ι r (word d.val.2 a ^ e) = 1) := by
  obtain ⟨A, hb, ht⟩ := tensor_inertia ι (Module.finBasis ℂ (FrameSpace F))
    (frameGL r) (frameGL_fg r) (matrices hs he r.monodromy) m
    (matrices_finite hs he r.monodromy m)
  have inj : Function.Injective (frameGL r) :=
    (complexGL_injective _).comp Subtype.coe_injective
  obtain ⟨B, π, real⟩ := realization r.monodromy A.base
  obtain ⟨W, τ, realT⟩ := realization r.monodromy (A.tensor ι)
  obtain ⟨hp, ⟨b⟩⟩ := real.2.2.2
  obtain ⟨hp', ⟨t⟩⟩ := realT.2.2.2
  obtain ⟨u, onto, comm⟩ := A.project_fiber ι b t
  refine ⟨A, B, W, π, τ, hb.of_injective inj, ht, real, realT, hp, hp', u, onto, comm, ?_⟩
  let T := fun d : SliceTuples j I r.o (normalSlice hs he) => d.val.2
  intro d a ha e
  constructor
  · intro h z
    have ho : e ≤ m ∨ IsOfFinOrder (frameGL r (r.monodromy (word d.val.2 a))) := by
      simpa only [← orderOf_ne_zero_iff, orderOf_injective _ inj] using h
    exact (hb.closed_iff b T d a ha e ho z).trans (map_eq_one_iff _ inj)
  · intro h z
    exact ht.closed_iff t T d a ha e h z

end Frame
end Positive.Active.Deng.TensorQuotient
end
