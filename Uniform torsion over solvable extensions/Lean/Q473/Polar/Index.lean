import Mathlib

/-!
The index calculation in Q473, §3.3. Here `L` models the two copies of the
short lattice, `E` the two copies of the whole lattice, and `j` the inclusion.
-/

namespace Q473.Polar

variable {L E V : Type*} [AddCommGroup L] [AddCommGroup E] [AddCommGroup V]

/-- The integral map before reduction. -/
def intersectionDifference (j Z : L →+ E) : L × L →+ E where
  toFun t := j t.2 - Z t.1
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [Prod.snd_add, Prod.fst_add, map_add]
    abel

/-- The multiples of a natural number in an additive lattice. -/
def latticeMultiples (m : ℕ) (E : Type*) [AddCommGroup E] : AddSubgroup E :=
  AddMonoidHom.range
    ({ toFun := fun x => m • x
       map_zero' := smul_zero m
       map_add' := fun x y => smul_add m x y } : E →+ E)

/-- The scaled intersection, defined by the integral divisibility condition. -/
def intersectionLattice (p : ℕ) (j Z : L →+ E) : AddSubgroup (L × L) :=
  (latticeMultiples (p ^ 2) E).comap (intersectionDifference j Z)

theorem mem_intersectionLattice (p : ℕ) (j Z : L →+ E) (x y : L) :
    (x, y) ∈ intersectionLattice p j Z ↔ ∃ w : E, (p ^ 2 : ℕ) • w = j y - Z x :=
  Iff.rfl

/-- The map to the residue group. -/
def intersectionMap (j Z : L →+ E) (red : E →+ V) : L × L →+ V :=
  red.comp (intersectionDifference j Z)

theorem intersectionMap_apply (j Z : L →+ E) (red : E →+ V) (x y : L) :
    intersectionMap j Z red (x, y) = red (j y - Z x) :=
  rfl

theorem intersectionLattice_eq_ker (p : ℕ) (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, (p ^ 2 : ℕ) • w = e) :
    intersectionLattice p j Z = (intersectionMap j Z red).ker := by
  apply AddSubgroup.ext
  rintro ⟨x, y⟩
  rw [mem_intersectionLattice, AddMonoidHom.mem_ker, intersectionMap_apply, hred]

/-- The canonical quotient realizes the required kernel without any choice of basis. -/
theorem intersectionLattice_eq_quotient_ker (p : ℕ) (j Z : L →+ E) :
    intersectionLattice p j Z =
      (intersectionMap j Z (QuotientAddGroup.mk' (latticeMultiples (p ^ 2) E))).ker := by
  apply intersectionLattice_eq_ker
  intro e
  exact QuotientAddGroup.eq_zero_iff e

theorem intersectionLattice_index (p : ℕ) (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, (p ^ 2 : ℕ) • w = e) :
    (intersectionLattice p j Z).index = Nat.card (intersectionMap j Z red).range := by
  rw [intersectionLattice_eq_ker p j Z red hred, AddSubgroup.index_ker]

/-- Only elements of the image need to be killed by the square of the prime. -/
theorem intersectionMap_card_prime_pow [Finite V] {p : ℕ} (hp : p.Prime)
    (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, (p ^ 2 : ℕ) • w = e) :
    ∃ n : ℕ, Nat.card (intersectionMap j Z red).range = p ^ n := by
  letI : Fact p.Prime := ⟨hp⟩
  apply IsAddPGroup.iff_card.mp
  rintro ⟨v, t, rfl⟩
  refine ⟨2, Subtype.ext ?_⟩
  change (p ^ 2 : ℕ) • red (intersectionDifference j Z t) = 0
  rw [← map_nsmul]
  exact (hred _).mpr ⟨_, rfl⟩

theorem intersectionLattice_index_prime_pow [Finite V] {p : ℕ} (hp : p.Prime)
    (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, (p ^ 2 : ℕ) • w = e) :
    ∃ n : ℕ, (intersectionLattice p j Z).index = p ^ n := by
  rw [intersectionLattice_index p j Z red hred]
  exact intersectionMap_card_prime_pow hp j Z red hred

/-- Coordinate reduction on a free integral lattice. -/
def coordinateReduction (p : ℕ) (ι : Type*) : (ι → ℤ) →+ (ι → ZMod (p ^ 2)) where
  toFun x i := (x i : ZMod (p ^ 2))
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

theorem coordinateReduction_kernel (p : ℕ) (ι : Type*) (e : ι → ℤ) :
    coordinateReduction p ι e = 0 ↔ ∃ w : ι → ℤ, (p ^ 2 : ℕ) • w = e := by
  constructor
  · intro h
    have hd (i : ι) : ((p ^ 2 : ℕ) : ℤ) ∣ e i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e i) (p ^ 2)).mp (congrFun h i)
    choose w hw using hd
    refine ⟨w, ?_⟩
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact (hw i).symm
  · rintro ⟨w, rfl⟩
    funext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

theorem intersectionLattice_index_free {p : ℕ} (hp : p.Prime) {ι : Type*} [Finite ι]
    (j Z : L →+ (ι → ℤ)) :
    ∃ n : ℕ, (intersectionLattice p j Z).index = p ^ n := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact intersectionLattice_index_prime_pow hp j Z (coordinateReduction p ι)
    (coordinateReduction_kernel p ι)

end Q473.Polar
