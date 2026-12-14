import Q473.Division.PoincareFactors
import Q473.Division.FiniteProducts
import Q473.Division.IsogenyInverse

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.ModelBridge
namespace Q473.Division.PoincareFactors

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {P : AbelianVariety k}
  (s : PoincareFactors P)

/-- Realize the geometric point addition homomorphism on the finite product.
All projections come from the same inverse and have the same multiplier. -/
theorem projection_exists (hs : Function.Surjective (s.addition (CMBasePoint k)))
    [Finite (s.addition (CMBasePoint k)).ker] :
    ∃ (n : ℕ) (proj : ∀ b, Fin (s.count b) → GroundMap P (s.B b)), 0 < n ∧
      groundSum (fun b => groundSum (fun i =>
        (s.inc b i).comp (proj b i))) = GroundMap.times P n ∧
      (∀ b i, (proj b i).comp (s.inc b i) = GroundMap.times (s.B b) n) ∧
      ∀ b i j, i ≠ j → (proj b i).comp (s.inc b j) = groundZero _ _ := by
  classical
  obtain ⟨D,e,he⟩ := finite_product_exists (fun a : s.index => s.B a.1)
  let f : GroundMap D P := {
    app T := (s.addition T).comp (e T).toAddMonoidHom
    natural := by
      intro S T v x
      change s.addition S (e S (D.restrict v x)) = P.restrict v (s.addition T (e T x))
      rw [← s.addition_natural]
      exact congrArg (s.addition S) (funext (he v x)) }
  let T := CMBasePoint k
  have hsurj : Function.Surjective (f.app T) := hs.comp (e T).surjective
  let j : (f.app T).ker → (s.addition T).ker := fun x => ⟨e T x.val,x.property⟩
  have : Finite (f.app T).ker := Finite.of_injective j fun _ _ h =>
    Subtype.ext ((e T).injective (congrArg Subtype.val h))
  obtain ⟨n,r,hn,hr,hf⟩ := quasiInverse_both_of_points f hsurj
  let proj (b : s.I) (i : Fin (s.count b)) : GroundMap P (s.B b) := {
    app U := AddMonoidHom.mk' (fun x => e U (r.app U x) ⟨b,i⟩) (by
      intro x y
      rw [map_add, map_add, Pi.add_apply])
    natural := by
      intro U V v x
      change e U (r.app U (P.restrict v x)) ⟨b,i⟩ =
        (s.B b).restrict v (e V (r.app V x) ⟨b,i⟩)
      rw [r.natural, he] }
  have eval (b : s.I) (i : Fin (s.count b)) (x : (s.B b).sections T) :
      e T (r.app T ((s.inc b i).app T x)) =
        n • (Pi.single (⟨b,i⟩ : s.index) x : s.total T) := by
    let y : s.total T := Pi.single ⟨b,i⟩ x
    have h : f.app T ((e T).symm y) = (s.inc b i).app T x :=
      (congrArg (s.addition T) ((e T).apply_symm_apply y)).trans (s.addition_single T b i x)
    have h' : r.app T (f.app T ((e T).symm y)) = n • (e T).symm y :=
      congrArg (fun u : GroundMap D D => u.app T ((e T).symm y)) hr
    rw [← h, h', map_nsmul, AddEquiv.apply_symm_apply]
  refine ⟨n,proj,hn,groundMap_ext _ _ ?_,?_,?_⟩
  · exact congrArg (fun u : GroundMap P P => u.app T) hf
  · intro b i
    apply groundMap_ext
    apply AddMonoidHom.ext
    intro x
    change e T (r.app T ((s.inc b i).app T x)) ⟨b,i⟩ = n • x
    rw [eval, Pi.smul_apply, Pi.single_eq_same]
  · intro b i j h
    apply groundMap_ext
    apply AddMonoidHom.ext
    intro x
    change e T (r.app T ((s.inc b j).app T x)) ⟨b,i⟩ = 0
    have ne : (⟨b,i⟩ : s.index) ≠ ⟨b,j⟩ := by simpa using h
    rw [eval, Pi.smul_apply, Pi.single_eq_of_ne ne, smul_zero]

end Q473.Division.PoincareFactors
