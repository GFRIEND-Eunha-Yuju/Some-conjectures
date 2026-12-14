import Q474.Arithmetic.SimplePrimeTail
import Q474.Arithmetic.TorusPrimeCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "A" => AddMonoidAlgebra K (ι → ℤ)

def pureLift (x : A) : AddMonoidAlgebra K (Option ι → ℤ) :=
  AddMonoidAlgebra.mapDomain (fun b : ι → ℤ => fun j : Option ι => j.elim 0 b) x

theorem pureLift_eq (x : A) : pureLift x =
    torusEmbed (MonoidAlgebra.mapRingHom Λ Polynomial.C
      (AddMonoidAlgebra.toMultiplicative K (ι → ℤ) x)) := by
  let e : (ι → ℤ) →+ (Option ι → ℤ) :=
    { toFun := fun b j => j.elim 0 b
      map_zero' := by funext j; cases j <;> rfl
      map_add' := by intro a b; funext j; cases j <;> simp }
  change AddMonoidAlgebra.mapDomainRingHom K e x = _
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single b c =>
    change AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single b c) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    simp only [AddMonoidAlgebra.toMultiplicative_single,MonoidAlgebra.mapRingHom_single,
      torusEmbed_single,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    change _ = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single _ 1
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
    rfl

theorem effective_pureLift :
    Can (ALL (ι K : Type) [Field K] [ERep ι] [ERep K], finData ι ⟶ₑ
      INPUT x : AddMonoidAlgebra K (ι → ℤ), getE (pureLift x)) := by
  eff_intro' ι K x
  unfold pureLift
  eff

theorem pureLift_support {x : A} (hx : Prime x) :
    1 < ((pureLift x).coeff.support.image (fun w => w ∘ some)).card := by
  let p := AddMonoidAlgebra.toMultiplicative K (ι → ℤ) x
  have hp : Prime p := (MulEquiv.prime_iff (AddMonoidAlgebra.toMultiplicative K (ι → ℤ))).mpr hx
  let q := MonoidAlgebra.mapRingHom Λ Polynomial.C p
  have hs : 1 < q.coeff.support.card := by
    rw [show q = MonoidAlgebra.mapRingHom Λ Polynomial.C p from rfl,constant_support]
    exact laurent_prime_support hp
  rw [pureLift_eq]
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨u,hu,eu⟩ := Counter.torusEmbed_support q a ha
  obtain ⟨w,hw,ew⟩ := Counter.torusEmbed_support q b hb
  refine Finset.one_lt_card.mpr ⟨a.toAdd,Finset.mem_image.mpr ⟨u,hu,eu⟩,
    b.toAdd,Finset.mem_image.mpr ⟨w,hw,ew⟩,fun h => hne ?_⟩
  exact congrArg Multiplicative.ofAdd h

variable [NumberField K]

theorem pureLift_primes (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → A) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    (∀ i, Prime (pureLift (p i))) ∧
    (∀ i j, i ≠ j → ¬ Associated (pureLift (p i)) (pureLift (p j))) := by
  let e := AddMonoidAlgebra.toMultiplicative K (ι → ℤ)
  have hprime : ∀ i, Prime (e (p i)) := fun i => (MulEquiv.prime_iff e).mpr (hp i)
  have hdis (i j) (h : i ≠ j) (ha : Associated (e (p i)) (e (p j))) : False :=
    hd i j h (by simpa using Associated.map e.symm ha)
  obtain ⟨hq,hdq,ht⟩ := constant_family _ hprime hdis
  simp only [pureLift_eq]
  exact embed_primes g hg χ hχ hinj _ hq hdq ht

end
end Q474.Arithmetic
