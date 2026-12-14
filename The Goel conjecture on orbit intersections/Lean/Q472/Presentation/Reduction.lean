import Q472.Presentation.Actions
import Q472.Presentation.Descent
import Q472.Presentation.Labelled
import Q472.Presentation.Projection

/-! From a Noetherian group with finite fibre tests to finitely many lattice orbits. -/

namespace Q472.Presentation.Reduction

open Q472.Geometry.Reduction

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s : ℕ}
variable (f : (Fin s → ℤ) →+ G) (P : Projection f)

def orbit (φ : G →+ G) (hs : ∀ c, ∃ d, f d = φ (f c))
    (p t : G) (hp : ∃ c, f c = p) (ht : ∃ c, f c = t) :
    Orbit P.project (Modulus.reduce P.modulus P.positive) where
  initial := Actions.coords f p hp
  advance x := Actions.lift f φ hs x + Actions.coords f t ht
  linear := P.project.comp (Actions.lift f φ hs)
  translation := P.project (Actions.coords f t ht)
  transition a := Modulus.reduce P.modulus P.positive
    (Actions.lift f φ hs (Modulus.rep a) + Actions.coords f t ht)
  free_step := Descent.affine_step P.modulus P.positive f P.project P.detects P.idem
    (Actions.lift f φ hs) φ (Actions.lift_spec f φ hs) (Actions.coords f t ht)
  finite_step := Modulus.affine_step P.modulus P.positive
    (Actions.lift f φ hs) (Actions.coords f t ht)

def matchesOnBranches
    (a b : Orbit P.project (Modulus.reduce P.modulus P.positive)) : Prop :=
  ∃ i : Fin (schedule a).size, ∃ j : Fin (schedule b).size,
    Descent.label f P.project (label (schedule a) i) =
      Descent.label f P.project (label (schedule b) j) ∧
    ∃ k l : ℕ, lifted (schedule a) i k = lifted (schedule b) j l

theorem branch_iff (φ ψ : G →+ G)
    (hφ : ∀ c, ∃ d, f d = φ (f c)) (hψ : ∀ c, ∃ d, f d = ψ (f c))
    (p q t u : G) (hp : ∃ c, f c = p) (hq : ∃ c, f c = q)
    (ht : ∃ c, f c = t) (hu : ∃ c, f c = u) :
    (∃ n m : ℕ, (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q) ↔
      matchesOnBranches f P (orbit f P φ hφ p t hp ht) (orbit f P ψ hψ q u hq hu) := by
  have h := Labelled.hit_iff f (Descent.label (D := P.modulus) f P.project)
    (Descent.labelled_eq_iff P.modulus P.positive f P.project P.detects P.idem)
    (schedule (orbit f P φ hφ p t hp ht)) (schedule (orbit f P ψ hψ q u hq hu))
  refine Iff.trans ?_ h
  change _ ↔ ∃ n m : ℕ, f (Actions.trajectory f φ hφ p t hp ht n) =
    f (Actions.trajectory f ψ hψ q u hq hu m)
  simp only [Actions.trajectory_spec]

theorem group_iff [IsNoetherian ℤ G] (φ ψ : G →+ G) (tests : FibreTests G)
    (p q t u : G) :
    (∃ n m : ℕ, (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q) ↔
    let seed := [p, q, t, u]
    let ev := Lists.evaluate (Common.chosenList φ ψ seed)
    let proj := Projection.compute ev tests PrimeExistence.of_noetherian
    matchesOnBranches ev proj
      (orbit ev proj φ (fun c => (Common.stable φ ψ seed c).1) p t
        (Common.seed_coords φ ψ seed (x := p) (by simp [seed]))
        (Common.seed_coords φ ψ seed (x := t) (by simp [seed])))
      (orbit ev proj ψ (fun c => (Common.stable φ ψ seed c).2) q u
        (Common.seed_coords φ ψ seed (x := q) (by simp [seed]))
        (Common.seed_coords φ ψ seed (x := u) (by simp [seed]))) := by
  let seed := [p, q, t, u]
  let ev := Lists.evaluate (Common.chosenList φ ψ seed)
  exact branch_iff ev (Projection.compute ev tests PrimeExistence.of_noetherian) φ ψ
    (fun c => (Common.stable φ ψ seed c).1) (fun c => (Common.stable φ ψ seed c).2)
    p q t u (Common.seed_coords φ ψ seed (x := p) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := q) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := t) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := u) (by simp [seed]))

end Q472.Presentation.Reduction
