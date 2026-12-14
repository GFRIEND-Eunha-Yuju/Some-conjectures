import Q473.DepthBridge.FunctorialLift

/-! Functoriality of the action on the two-factor Tate module. -/

namespace Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {J Z : Type} [Fintype J] [AddCommGroup Z]

/-- At each level a single natural number represents the scalar on every
coordinate of both factors. -/
private theorem levelMap_smul_nat (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]
    (a : ℕ) (s : ℤ_[p]) :
    ∃ b : ℕ, ∀ u : J → ℤ_[p], levelMap p J a (s • u) = b • levelMap p J a u := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(PadicInt.toZModPow a s).val, ?_⟩
  intro u
  rw [← map_nsmul]
  apply (tateCoordinates p J a).injective
  funext i
  change PadicInt.toZModPow a (s * u i) =
    PadicInt.toZModPow a ((PadicInt.toZModPow a s).val • u i)
  rw [nsmul_eq_mul, map_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]

/-- Compatible actions on geometric torsion points induce a ring action
on the integral product Tate module. -/
theorem lift_product_action (T : Subring (AddMonoid.End Z))
    (P : ∀ a, (TateLevel p J a × TateLevel p J a) →+ Z)
    (hi : ∀ a, Function.Injective (P a))
    (hk : ∀ a x, (p ^ a) • P a x = 0)
    (ho : ∀ a (z : Z), (p ^ a) • z = 0 → ∃ x, P a x = z)
    (htrans : ∀ m n : ℕ, m ≤ n → ∀ u v : J → ℤ_[p],
      (p ^ (n - m)) • P n (levelMap p J n u, levelMap p J n v) =
        P m (levelMap p J m u, levelMap p J m v)) :
    ∃ act : ↥T →+* Module.End ℤ_[p] ((J → ℤ_[p]) × (J → ℤ_[p])),
      ∀ a (t : ↥T) u v, t.val (P a (levelMap p J a u, levelMap p J a v)) =
        P a (levelMap p J a (act t (u, v)).1, levelMap p J a (act t (u, v)).2) := by
  let ev (a : ℕ) : ((J → ℤ_[p]) × (J → ℤ_[p])) →+ Z :=
    (P a).comp ((levelMap p J a).prodMap (levelMap p J a)).toAddMonoidHom
  have hext (x y : (J → ℤ_[p]) × (J → ℤ_[p])) (h : ∀ a, ev a x = ev a y) : x = y := by
    apply (lift_product_point P hi hk ho htrans (1 : AddMonoid.End Z) x.1 x.2).unique
    · intro a
      rfl
    · exact h
  have hscalar (a : ℕ) (s : ℤ_[p]) :
      ∃ b : ℕ, ∀ x, ev a (s • x) = b • ev a x := by
    obtain ⟨b, hb⟩ := levelMap_smul_nat p J a s
    refine ⟨b, ?_⟩
    intro x
    change P a (levelMap p J a (s • x.1), levelMap p J a (s • x.2)) =
      b • P a (levelMap p J a x.1, levelMap p J a x.2)
    rw [hb, hb]
    exact map_nsmul (P a) b (levelMap p J a x.1, levelMap p J a x.2)
  choose f hf using fun (t : ↥T) (x : (J → ℤ_[p]) × (J → ℤ_[p])) =>
    (lift_product_point P hi hk ho htrans t.val x.1 x.2).exists
  have hact (t : ↥T) (x : (J → ℤ_[p]) × (J → ℤ_[p])) (a : ℕ) :
      ev a (f t x) = t.val (ev a x) := (hf t x a).symm
  let lin (t : ↥T) : Module.End ℤ_[p] ((J → ℤ_[p]) × (J → ℤ_[p])) :=
    { toFun := f t
      map_add' := by
        intro x y
        apply hext
        intro a
        simp only [hact, map_add]
      map_smul' := by
        intro s x
        change f t (s • x) = s • f t x
        apply hext
        intro a
        obtain ⟨b, hb⟩ := hscalar a s
        rw [hact, hb, hb, hact, map_nsmul] }
  have heval (t : ↥T) (x : (J → ℤ_[p]) × (J → ℤ_[p])) (a : ℕ) :
      ev a (lin t x) = t.val (ev a x) := hact t x a
  let act : ↥T →+* Module.End ℤ_[p] ((J → ℤ_[p]) × (J → ℤ_[p])) :=
    { toFun := lin
      map_zero' := by
        apply LinearMap.ext
        intro x
        apply hext
        intro a
        change ev a (lin 0 x) = ev a 0
        rw [heval, map_zero] <;> rfl
      map_one' := by
        apply LinearMap.ext
        intro x
        apply hext
        intro a
        exact heval 1 x a
      map_add' := by
        intro t u
        apply LinearMap.ext
        intro x
        apply hext
        intro a
        change ev a (lin (t + u) x) = ev a (lin t x + lin u x)
        rw [heval, map_add, heval, heval] <;> rfl
      map_mul' := by
        intro t u
        apply LinearMap.ext
        intro x
        apply hext
        intro a
        change ev a (lin (t * u) x) = ev a (lin t (lin u x))
        rw [heval, heval, heval] <;> rfl }
  exact ⟨act, fun a t u v => hf t (u, v) a⟩

end Q473.DepthBridge
