import PositiveGraphValid
import PositiveProjectiveNorm
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  {s : List (𝓞 K)} {V W : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
  {δ : Datum D a} {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  (F : δ.Frame (jointBase K ≫ b))

def graph_of_charts {B n r m : ℕ}
    (G : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Fin r → qbar))
    (stable : ∀ (σ : GK E) x y, y ∈ G x →
      (fun i => σ.val (y i)) ∈ G (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x))
    (H : (Spec (CommRingCat.of qbar) ⟶ D.U) → Fin m → Witness (Fin r → qbar) n)
    (equiv : ∀ x i w u v, (H x i).holds w u v → ∀ σ : GK E,
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x →
      (H x i).holds (fun j => σ.val (w j)) (fun j => σ.val (u j)) (fun j => σ.val (v j)))
    (cover : ∀ x, ∃ Y : Fin m → qbar, Y ≠ 0 ∧ ∀ i, Y i ≠ 0 → ∀ w ∈ G x,
      ∃ u v, (H x i).holds w u v ∧
      ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p)
        (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
        Spec.map (CommRingCat.ofHom ι) ≫ x =
          Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z →
        (∀ j, ‖ι (Y j / Y i)‖ ≤ 1) → (∀ j, ‖ι (u j)‖ ≤ 1) ∧ (∀ j, ‖ι (v j)‖ ≤ 1)) :
    Graph D E B n r where
  values := G
  stable := stable
  size := by
    intro x
    obtain ⟨Y,hY,hy⟩ := cover x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hY
    refine ⟨H x i, fun w hw => ?_⟩
    obtain ⟨u,v,h,_⟩ := hy i hi w hw
    exact ⟨u,v,h⟩
  charts := by
    intro p hp ι x z hz w hw
    obtain ⟨Y,hY,hy⟩ := cover x
    have hn : (fun j => ι (Y j)) ≠ 0 := by
      intro he
      exact hY (funext fun j => ι.injective ((congrFun he j).trans (map_zero ι).symm))
    obtain ⟨i,hi,_,y,_,he⟩ := positive_projective_normalize _ hn
    have hi' : Y i ≠ 0 := fun e => hi (by simp [e])
    obtain ⟨u,v,h,hint⟩ := hy i hi' w hw
    have hc : ∀ j, ‖ι (Y j / Y i)‖ ≤ 1 := by
      intro j
      rw [map_div₀, ← he j]
      exact (y j).property
    obtain ⟨hu,hv⟩ := hint p hp ι z hz hc
    exact ⟨H x i,u,v,hu,hv,h,equiv x i w u v h⟩

#print axioms graph_of_charts
end
end Positive
