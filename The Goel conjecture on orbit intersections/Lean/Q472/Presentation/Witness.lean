import Q472.Prefix
import Q472.Abelian.ProjectiveCompile

/-!
Decision and witness recovery for the original rational points. The solver
is used on matrix tails only. Prefix.run covers the frozen indices, and
Recovery.recover searches the original times on the encoded point type X.
No equality test on scheme hom-sets is needed.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472.Presentation.Witness

open Q472.Abelian

variable (solve : ∀ {d : ℕ}, MatInstance d → ℕ → ℕ → Bool)
  (hs : ∀ {d : ℕ} (c : MatInstance d) (r s : ℕ),
    solve c r s = true ↔ Prefix.Tail c r s)

def runJobs {d : ℕ} (jobs : List (Job d)) : Bool :=
  jobs.any fun c => Prefix.run (solve (d := d)) c.problem

include hs in
theorem runJobs_iff {d : ℕ} (jobs : List (Job d)) :
    runJobs @solve jobs = true ↔ ∃ c ∈ jobs, ∃ k l : ℕ, c.problem.Hit k l := by
  unfold runJobs
  rw [List.any_eq_true]
  exact exists_congr fun c => and_congr_right fun _ =>
    Prefix.run_iff (solve (d := d)) (fun p r s => hs p r s) c.problem

private theorem recover_some {X : Type*} [DecidableEq X] (x y : ℕ → X)
    (b : Bool) (correct : b = true ↔ ∃ n m, x n = y m) (hb : b = true) :
    ∃ t : ℕ × ℕ, Recovery.recover x y b correct = some t ∧ x t.1 = y t.2 := by
  have h := Recovery.recover_spec x y b correct
  cases hr : Recovery.recover x y b correct with
  | none =>
    rw [hr] at h
    obtain ⟨n, m, he⟩ := correct.mp hb
    exact False.elim (h n m he)
  | some t =>
    rw [hr] at h
    exact ⟨t, rfl, h⟩

private theorem recover_none {X : Type*} [DecidableEq X] (x y : ℕ → X)
    (b : Bool) (correct : b = true ↔ ∃ n m, x n = y m) (hb : b = false) :
    Recovery.recover x y b correct = none := by
  rw [Recovery.recover, dite_eq_right (by simp [hb])]

section Computation

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

def decisionCore (noeth : IsNoetherian ℤ X) (f g : X → X)
    (hf : AffineIdentity f) (hg : AffineIdentity g) (tests : FibreTests X) (p q : X) : Bool :=
  letI : IsNoetherian ℤ X := noeth
  runJobs @solve (pointJobs f g hf hg tests p q)

def recoverCore (f g : X → X) (p q : X) (b : Bool)
    (correct : b = true ↔ ∃ n m : ℕ, f^[n] p = g^[m] q) : Option (ℕ × ℕ) :=
  Recovery.recover (fun n => f^[n] p) (fun m => g^[m] q) b correct

end Computation

variable {R S K X : Type*} [CommRing R] [CommRing S] [Field K] [NumberField K]
  [Algebra K S] [AddCommGroup X] [Encodable S] [DecidableEq S] [DecidableEq K]
  [DecidableEq X] {d s : ℕ}

/-- The geometric point group supplies only a proof of finiteness. The
chart data themselves come entirely from the encoded input. -/
def testsCore (P : Coordinates R S K X d s) (basis : FieldRoots.Data K)
    (hfin : ∀ (x : X) (m : ℕ), 2 ≤ m → ∀ (i : Fin d) (b : R × (Fin d → R)),
      b ∈ Projective.branches (P.data x) m →
      Module.Finite K (S ⧸ Ideal.span (Set.range (Projective.system (P.data x) i b)))) :
    FibreTests X :=
  letI := basis.operations
  let family : X → Atlas.Input R S K X d s := fun x =>
    { D := P.data x
      M := P.rational x
      finite := hfin x
      coord := P.coord
      ev := P.ev
      on_coord := P.on_coord
      agree := P.agree x
      read := P.read
      read_spec := P.read_spec x }
  Atlas.fibreTests (Codes.ofOperations K S) (FieldRoots.roots basis)
    (FieldRoots.roots_spec basis) family P.target

variable {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

local instance commWitness : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
    {z : GeometricPoints G | m • z = y}.Finite)
  (basis : FieldRoots.Data K) (P : Coordinates R S K X d s)
  (realizes : P.Realizes (GeometricPoints G))
  (e : X ≃+ Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (F H : G ⟶ G) (f g : X → X)
  (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F))
  (eg : ∀ x, e (g x) = Additive.ofMul ((e x).toMul ≫ H))
  (p q : X)

def decision : Bool :=
  decisionCore @solve (coordinates_noetherian e fg) f g
    (affine_of_scheme e F f ef) (affine_of_scheme e H g eg)
    (testsCore P basis (P.finite realizes finite)) p q

include hs in
theorem decision_iff :
    decision @solve fg finite basis P realizes e F H f g ef eg p q = true ↔
      ∃ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul =
        (fun x => x ≫ H)^[m] (e q).toMul := by
  let _ : IsNoetherian ℤ X := coordinates_noetherian e fg
  exact (runJobs_iff @solve @hs (pointJobs f g (affine_of_scheme e F f ef)
    (affine_of_scheme e H g eg) (projectiveTests P realizes finite basis) p q)).trans
    (compileProjective_hit fg finite basis P realizes e F H f g ef eg p q).symm

omit [NumberField K] [DecidableEq K] [DecidableEq X] in
include ef eg in
theorem times_iff (n m : ℕ) :
    f^[n] p = g^[m] q ↔
      (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul := by
  have hf := evaluation_iterate e f (fun x => Additive.ofMul (x.toMul ≫ F)) ef p n
  have hg := evaluation_iterate e g (fun x => Additive.ofMul (x.toMul ≫ H)) eg q m
  exact e.injective.eq_iff.symm.trans
    ⟨fun h => hf.trans (h.trans hg.symm), fun h => hf.symm.trans (h.trans hg)⟩

include hs in
theorem encoded_iff :
    decision @solve fg finite basis P realizes e F H f g ef eg p q = true ↔
      ∃ n m : ℕ, f^[n] p = g^[m] q :=
  (decision_iff @solve @hs fg finite basis P realizes e F H f g ef eg p q).trans
    (exists_congr fun n => exists_congr fun m => (times_iff e F H f g ef eg p q n m).symm)

def recover : Option (ℕ × ℕ) :=
  recoverCore f g p q
    (decision @solve fg finite basis P realizes e F H f g ef eg p q)
    (encoded_iff @solve @hs fg finite basis P realizes e F H f g ef eg p q)

theorem positive
    (h : decision @solve fg finite basis P realizes e F H f g ef eg p q = true) :
    ∃ n m : ℕ, recover @solve @hs fg finite basis P realizes e F H f g ef eg p q =
        some (n, m) ∧
      (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul := by
  obtain ⟨⟨n, m⟩, hr, he⟩ := recover_some (fun n => f^[n] p) (fun m => g^[m] q) _
    (encoded_iff @solve @hs fg finite basis P realizes e F H f g ef eg p q) h
  exact ⟨n, m, hr, (times_iff e F H f g ef eg p q n m).mp he⟩

theorem negative
    (h : decision @solve fg finite basis P realizes e F H f g ef eg p q = false) :
    recover @solve @hs fg finite basis P realizes e F H f g ef eg p q = none ∧
      ∀ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul ≠
        (fun x => x ≫ H)^[m] (e q).toMul := by
  refine ⟨recover_none (fun n => f^[n] p) (fun m => g^[m] q) _
    (encoded_iff @solve @hs fg finite basis P realizes e F H f g ef eg p q) h, ?_⟩
  intro n m he
  have ht := (decision_iff @solve @hs fg finite basis P realizes e F H f g ef eg p q).mpr
    ⟨n, m, he⟩
  exact Bool.false_ne_true (h.symm.trans ht)

end Q472.Presentation.Witness
