import PositiveProjected
import PositiveGraphMatrix
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

variable {E : IntermediateField ℚ ℂ} [NumberField E] {R : Type} [CommRing R]
  {r n : ℕ}

def atlasValues (P : Projected R (Fin k ⊕ Fin r)) (f : R →+* qbar)
    (x : Spec (CommRingCat.of qbar) ⟶ D.U) : Set (Fin r → qbar) :=
  {y | P.Holds f (Sum.elim (coordinates T x) y)}

theorem atlasValues_stable (P : Projected R (Fin k ⊕ Fin r)) (f : R →+* qbar)
    (hf : ∀ c, (f c : ℂ) ∈ E) (σ : GK E)
    (x : Spec (CommRingCat.of qbar) ⟶ D.U) (y : Fin r → qbar)
    (hy : y ∈ atlasValues T P f x) :
    (fun i => σ.val (y i)) ∈ atlasValues T P f (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x) := by
  have he : σ.val.toRingHom.comp f = f := RingHom.ext fun c =>
    (mem_GK E).mp σ.property (f c) (hf c)
  have h := P.transport f σ.val.toRingHom he (x := Sum.elim (coordinates T x) y) hy
  rw [map_elim] at h
  unfold atlasValues coordinates
  rw [coord_pre]
  exact h

def atlasWitness (H : Projected R (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) (f : R →+* qbar)
    (x : Spec (CommRingCat.of qbar) ⟶ D.U) (y : Fin r → qbar) (u v : Fin n → qbar) :=
  H.Holds f (Sum.elim (coordinates T x) (Sum.elim y (Sum.elim u v)))

theorem atlasWitness_stable (H : Projected R (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) (f : R →+* qbar)
    (hf : ∀ c, (f c : ℂ) ∈ E) (x : Spec (CommRingCat.of qbar) ⟶ D.U)
    (y : Fin r → qbar) (u v : Fin n → qbar) (h : atlasWitness T H f x y u v)
    (σ : GK E) (hx : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x) :
    atlasWitness T H f x (fun i => σ.val (y i)) (fun i => σ.val (u i)) (fun i => σ.val (v i)) := by
  have he : σ.val.toRingHom.comp f = f := RingHom.ext fun c =>
    (mem_GK E).mp σ.property (f c) (hf c)
  have hh := H.transport f σ.val.toRingHom he
    (x := Sum.elim (coordinates T x) (Sum.elim y (Sum.elim u v))) h
  have hc : (fun i => σ.val.toRingHom (coordinates T x i)) = coordinates T x := by
    have eq := coord_pre T.u x σ.val.toRingHom
    rw [hx] at eq
    exact funext fun i => DFunLike.congr_fun eq.symm (T.l i)
  rw [map_elim,map_elim,map_elim,hc] at hh
  exact hh

#print axioms atlasValues_stable
#print axioms atlasWitness_stable
end
end Positive
