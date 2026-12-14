import Q473.DepthBridge.GeometricQuotient
import Q473.Variety.Exact

noncomputable section
namespace Q473.DepthBridge
open Q473.Variety Q473.Main

/-- A surjection with finite kernel is an isomorphism on m-torsion
for m equal to the cardinality of the kernel plus one. -/
theorem division_card_quotient {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (surj : Function.Surjective f) [Finite f.ker] :
    let m := Nat.card f.ker + 1
    Nat.card ↥(division X m) = Nat.card ↥(division Y m) := by
  let m := Nat.card f.ker + 1
  have fixed (x : X) (hx : f x = 0) : m • x = x := by
    have h := congrArg (fun t : f.ker => (t : X))
      (show Nat.card f.ker • (⟨x, hx⟩ : f.ker) = 0 from card_nsmul_eq_zero')
    change Nat.card f.ker • x = 0 at h
    rw [show m = Nat.card f.ker + 1 from rfl, add_smul, h, zero_add, one_smul]
  let g : ↥(division X m) → ↥(division Y m) := fun x =>
    ⟨f x.val, by
      change m • f x.val = 0
      rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]⟩
  apply Nat.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    have hxy : f x.val = f y.val := congrArg Subtype.val h
    have e := fixed (x.val - y.val) (by rw [map_sub, hxy, sub_self])
    rw [smul_sub, show m • x.val = 0 from x.property, show m • y.val = 0 from y.property,
      sub_self] at e
    exact Subtype.ext (sub_eq_zero.mp e.symm)
  · intro y
    obtain ⟨x, hx⟩ := surj y.val
    have h : f (m • x) = 0 := by rw [map_nsmul, hx]; exact y.property
    refine ⟨⟨x - m • x, ?_⟩, Subtype.ext ?_⟩
    · change m • (x - m • x) = 0
      rw [smul_sub, fixed _ h, sub_self]
    · change f (x - m • x) = y.val
      rw [map_sub, h, sub_zero, hx]

/-- Quotient existence and the universal property, without any dimension
or degree assertion. -/
def FiniteSubgroupQuotients : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (W : AddSubgroup A.Points), (W : Set A.Points).Finite →
    (∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points)) →
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      Function.Surjective f.pts ∧ f.pts.ker = W ∧
      ∀ (D : AbelianVariety K) (h : GroundMap A D), W ≤ h.pts.ker →
        ∃ u : GroundMap B D, ∀ x, u.pts (f.pts x) = h.pts x

theorem finite_quotients_of_comparison (hq : FiniteSubgroupQuotients)
    (hc : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      ∃ ι : AlgebraicClosure K →+* ℂ,
        Nonempty (A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))) :
    HasFiniteQuotients := by
  intro K _ _ A W hf hs
  obtain ⟨B, f, surj, ker, lift⟩ := hq A W hf hs
  refine ⟨B, f, ?_, surj, ker, lift⟩
  let : Finite f.pts.ker := by rw [ker]; exact hf.to_subtype
  let m := Nat.card f.pts.ker + 1
  have hm : 1 < m := Nat.succ_lt_succ Nat.card_pos
  have card (X : AbelianVariety K) : Nat.card ↥(division X.Points m) = m ^ (2 * X.dim) := by
    obtain ⟨ι, ⟨e⟩⟩ := hc X
    exact (X.division_card_eq ι e m (by omega)).2
  have eq : m ^ (2*A.dim) = m ^ (2*B.dim) :=
    (card A).symm.trans ((division_card_quotient f.pts surj).trans (card B))
  have := (pow_right_strictMono₀ hm).injective eq
  omega

end Q473.DepthBridge
