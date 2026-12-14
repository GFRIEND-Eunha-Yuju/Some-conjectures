import Mathlib

/-!
The image bound in Q473, §3.3.  The inclusion of the two short lattices
has an integral retraction.  A primitive vector in the quotient supplies
an integral functional killing that inclusion and taking value 1 on
the extra vector `-Z x₀`.
-/

namespace Q473.Polar

variable {L E V : Type*} [AddCommGroup L] [AddCommGroup E] [AddCommGroup V]

private theorem projection_mod_eq {n : ℕ} (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, n • w = e)
    (φ : E →+ ℤ) {a b : E} (h : red a = red b) :
    (φ a : ZMod n) = (φ b : ZMod n) := by
  obtain ⟨w, hw⟩ := (hred (a - b)).mp (by rw [map_sub, h, sub_self])
  apply sub_eq_zero.mp
  rw [← Int.cast_sub, ← map_sub, ← hw, map_nsmul, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- One can recover all the integral coordinates modulo `n` from the image
of the intersection map. The retraction may take any value on `Z x₀`. -/
theorem intersection_image_embedding {n i : ℕ} [NeZero n]
    (basis : L ≃+ (Fin (2 * i) → ℤ)) (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, n • w = e)
    (f : L × L →+ V) (hf : ∀ x y, f (x, y) = red (j y - Z x))
    (π : E →+ L) (hπ : ∀ y, π (j y) = y)
    (φ : E →+ ℤ) (hφ : ∀ y, φ (j y) = 0)
    (x₀ : L) (hx : φ (Z x₀) = -1) :
    Nonempty (((Fin (2 * i) → ZMod n) × ZMod n) ↪ f.range) := by
  let lift : (Fin (2 * i) → ZMod n) → L :=
    fun u => basis.symm (fun k => ((u k).val : ℤ))
  let encode : (Fin (2 * i) → ZMod n) × ZMod n → f.range :=
    fun t => ⟨f (t.2.val • x₀, lift t.1), ⟨(t.2.val • x₀, lift t.1), rfl⟩⟩
  have readExtra (y : L) (r : ZMod n) :
      (φ (j y - Z (r.val • x₀)) : ZMod n) = r := by
    rw [map_sub, hφ, map_nsmul, map_nsmul, hx, nsmul_eq_mul, mul_neg_one,
      zero_sub, neg_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨⟨encode, ?_⟩⟩
  rintro ⟨u, r⟩ ⟨v, s⟩ h
  have heq : f (r.val • x₀, lift u) = f (s.val • x₀, lift v) :=
    congrArg Subtype.val h
  rw [hf, hf] at heq
  have hrs := projection_mod_eq red hred φ heq
  rw [readExtra, readExtra] at hrs
  subst s
  rw [map_sub, map_sub, sub_eq_add_neg, sub_eq_add_neg] at heq
  have huv : red (j (lift u)) = red (j (lift v)) := add_right_cancel heq
  refine Prod.ext ?_ rfl
  funext k
  let coord : E →+ ℤ :=
    { toFun := fun a => basis (π a) k
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have hk := projection_mod_eq red hred coord huv
  change (basis (π (j (lift u))) k : ZMod n) = (basis (π (j (lift v))) k : ZMod n) at hk
  simpa only [hπ, lift, AddEquiv.apply_symm_apply, Int.cast_natCast,
    ZMod.natCast_zmod_val] using hk

/-- The image has at least `p^(4*i+2)` elements already by direct reduction
modulo `p²`. Primality is needed only for the separate prime-power assertion. -/
theorem intersection_image_card_lower {p i : ℕ} [NeZero p]
    (basis : L ≃+ (Fin (2 * i) → ℤ)) (j Z : L →+ E) (red : E →+ V)
    (hred : ∀ e : E, red e = 0 ↔ ∃ w : E, (p ^ 2 : ℕ) • w = e)
    (f : L × L →+ V) [Finite f.range] (hf : ∀ x y, f (x, y) = red (j y - Z x))
    (π : E →+ L) (hπ : ∀ y, π (j y) = y)
    (φ : E →+ ℤ) (hφ : ∀ y, φ (j y) = 0)
    (x₀ : L) (hx : φ (Z x₀) = -1) :
    p ^ (4 * i + 2) ≤ Nat.card f.range := by
  obtain ⟨emb⟩ := intersection_image_embedding basis j Z red hred f hf π hπ φ hφ x₀ hx
  refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective emb emb.injective)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, ← pow_add]
  congr 1
  omega

end Q473.Polar
