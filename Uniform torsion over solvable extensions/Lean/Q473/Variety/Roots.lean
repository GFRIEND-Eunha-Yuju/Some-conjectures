import Q473.Main.Fixed

/-! Coordinates on the full division subgroup of a real torus. -/

namespace Q473.Variety

open Q473.Main

/-- The standard additive character in each circle coordinate. -/
private noncomputable def torusRootMap (d n : ℕ) [NeZero n] :
    (Fin d → ZMod n) →+ ↥(division (Fin d → Additive Circle) n) where
  toFun x := ⟨fun i => Additive.ofMul (ZMod.toCircle (x i)), by
    change n • (fun i => Additive.ofMul (ZMod.toCircle (x i))) = 0
    funext i
    change ZMod.toCircle (x i) ^ n = 1
    exact (mem_rootsOfUnity' n (ZMod.rootsOfUnityAddChar n (x i)).val).mp
      (ZMod.rootsOfUnityAddChar n (x i)).property⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    change ZMod.toCircle (0 : ZMod n) = 1
    exact (ZMod.toCircle (N := n)).map_zero_eq_one
  map_add' x y := by
    apply Subtype.ext
    funext i
    change ZMod.toCircle (x i + y i) = ZMod.toCircle (x i) * ZMod.toCircle (y i)
    exact ZMod.toCircle.map_add_eq_mul (x i) (y i)

private theorem torusRootMap_bijective (d n : ℕ) [NeZero n] :
    Function.Bijective (torusRootMap d n) := by
  constructor
  · intro x y h
    funext i
    apply ZMod.injective_toCircle
    exact congrArg (fun z : ↥(division (Fin d → Additive Circle) n) => (z.val i).toMul) h
  · intro z
    have hz : n • z.val = 0 := z.property
    have hex : ∀ i : Fin d, ∃ a : ZMod n, ZMod.toCircle a = (z.val i).toMul := by
      intro i
      have hp : (z.val i).toMul ^ n = 1 := congrFun hz i
      obtain ⟨a, ha⟩ := (bijective_rootsOfUnityAddChar n).surjective
        (rootsOfUnity.mkOfPowEq (z.val i).toMul hp)
      exact ⟨a, congrArg (fun w : rootsOfUnity n Circle => w.val.val) ha⟩
    choose x hx using hex
    refine ⟨x, Subtype.ext ?_⟩
    funext i
    exact congrArg Additive.ofMul (hx i)

/-- The full n-torsion of a d-dimensional real torus in standard coordinates. -/
noncomputable def torusDivisionEquiv (d n : ℕ) (hn : 0 < n) :
    ↥(division (Fin d → Additive Circle) n) ≃+ (Fin d → ZMod n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact (AddEquiv.ofBijective (torusRootMap d n) (torusRootMap_bijective d n)).symm

theorem torusDivision_card (d n : ℕ) (hn : 0 < n) :
    Nat.card ↥(division (Fin d → Additive Circle) n) = n ^ d := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (torusDivisionEquiv d n hn).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end Q473.Variety
