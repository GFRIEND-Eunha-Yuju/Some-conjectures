import Q476.AlgoRealized
import Q476.AlgoDegreeTest
import Q476.AlgoBranches

/-! Connect geometric component tests, a selected step, normalized
curve models and the two polynomial witness families to the final list. -/

namespace Q476.Algo.ProjectiveInput

variable {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
  [Field L] [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
  {d s : ℕ} [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]
  {φ : K →+* L} {components : Fin s → DNF (Fin d) L}

/-- Uniform hypotheses restricted to the surface. No information about
future hitting times or injection of the orbit is required. -/
structure Certificates (a : ProjectiveInput K d) (k : ℕ)
    (g : ComponentLoci φ a.charts k components) : Prop where
  start : mapNormal φ a.P ∈ g.surface
  stable : ∀ p q, mapNormal φ p ∈ g.surface →
    projectiveStep a.charts p = some q → mapNormal φ q ∈ g.surface
  cover : ∀ p, mapNormal φ p ∈ g.surface →
    a.atlas.numerical.exceptional p = true →
    ∃ c, DNF.Holds (components c) (mapNormal φ p).val
  triple : ∃ m : ℕ, 0 < m ∧ ∀ p q r,
    mapNormal φ p ∈ g.surface →
    partialIterate (projectiveStep a.charts) k p = some q →
    partialIterate (projectiveStep a.charts) k q = some r →
    ¬ (a.atlas.numerical.exceptional p = true) →
    GeomPointwise.Witness ![p.val, r.val] q.val ![a.b, 1] m (4*a.b+2) (a.tripleCoeff : ℝ)
  pair : ∃ m : ℕ, 0 < m ∧ ∀ p q,
    mapNormal φ p ∈ g.surface →
    partialIterate (projectiveStep a.charts) (k*(a.degree+1)) p = some q →
    a.atlas.numerical.exceptional q = true →
    GeomPointwise.Witness ![p.val] q.val ![a.b^(a.degree+1)*a.degree+1] m 1 (a.pairCoeff : ℝ)

variable {a : ProjectiveInput K d} {k : ℕ} {g : ComponentLoci φ a.charts k components}

theorem Certificates.reached (cert : a.Certificates k g) (n : ℕ) (p : NormalPoint K d)
    (run : partialIterate (projectiveStep a.charts) n a.P = some p) :
    mapNormal φ p ∈ g.surface := by
  induction n generalizing p with
  | zero =>
    have hp : a.P = p := Option.some.inj run
    subst p
    exact cert.start
  | succ n ih =>
    obtain ⟨q, hq, step⟩ := partialIterate_prefix (projectiveStep a.charts) a.P p n 1 run
    rw [partialIterate_one] at step
    exact cert.stable q p (ih q hq) step

theorem Certificates.graphs (cert : a.Certificates k g) :
    a.Graphs k (componentTests φ a.charts k components) g.geometry := by
  obtain ⟨m, hm, triple⟩ := cert.triple
  obtain ⟨l, hl, pair⟩ := cert.pair
  refine {
    cover := ?_
    compatible := fun n p reached j hj q run =>
      g.compatible j hj p q (cert.reached n p reached) run
    triple := ⟨m, hm, fun n p q r reached => triple p q r (cert.reached n p reached)⟩
    pair := ⟨l, hl, fun n p q reached => pair p q (cert.reached n p reached)⟩
  }
  intro n p reached exceptional
  obtain ⟨c, hc⟩ := cert.cover p (cert.reached n p reached) exceptional
  exact ⟨c, (onComponent_iff (components c) (mapNormal φ p)).mpr hc⟩

/-- The step is obtained by integer search. The two polynomial families,
component geometry and normalized curve data are the geometric inputs. -/
theorem solve_arithmetic (a : ProjectiveInput K d) (degree : DegreeInput)
    (associated : a.b = degree.δ ^ degree.step.val)
    (g : ComponentLoci φ a.charts degree.step.val components)
    (certificate : degree.kernelGap a.b → a.Certificates degree.step.val g)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.atlas.coords a.atlas.decode a.charts f a.P)
    (models : Models a
      (atlasOrbit_defined a.atlas.coords a.atlas.decode a.charts f a.P defined atlas)
      degree.step.val (componentTests φ a.charts degree.step.val components))
    (equations : List (MvPolynomial (Fin d) K)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (models.solve (models.verified g.geometry
      (certificate (degree.kernel_gap a.b associated)).graphs)) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval Q.val p = 0 :=
  models.solve_correct g.geometry (certificate (degree.kernel_gap a.b associated)).graphs
    degree.step.property.1 f defined atlas equations eqs n

end Q476.Algo.ProjectiveInput
