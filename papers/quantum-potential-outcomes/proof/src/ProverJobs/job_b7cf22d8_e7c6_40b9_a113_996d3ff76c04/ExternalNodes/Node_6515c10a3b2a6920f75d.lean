import Lean
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Base

namespace PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Statlib.Imported.DualRepresentations in (open scoped ComplexOrder in (∀ {n m : ℕ}
    (phi : SquareMatrix n →ₗ[ℂ] SquareMatrix m)
    (hPhi : ∀ X : SquareMatrix n, X.IsHermitian → (phi X).IsHermitian)
    (phiAdj : SquareMatrix m →ₗ[ℂ] SquareMatrix n)
    (hAdj : ∀ (X : SquareMatrix n) (Y : SquareMatrix m),
      Matrix.trace ((phi X).conjTranspose * Y) =
        Matrix.trace (X.conjTranspose * phiAdj Y))
    (A : SquareMatrix n) (B : SquareMatrix m)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hFinite :
      let alpha : EReal := sSup ((fun X : SquareMatrix n => (tracePairing A X : EReal)) ''
        {X : SquareMatrix n | X.PosSemidef ∧ phi X = B})
      alpha ≠ ⊥ ∧ alpha ≠ ⊤)
    (hStrict : ∃ Y : SquareMatrix m, Y.IsHermitian ∧ (phiAdj Y - A).PosDef),
    let primal : Set (SquareMatrix n) := {X | X.PosSemidef ∧ phi X = B}
    let dual : Set (SquareMatrix m) := {Y | Y.IsHermitian ∧ (phiAdj Y - A).PosSemidef}
    let alpha : EReal := sSup ((fun X : SquareMatrix n => (tracePairing A X : EReal)) '' primal)
    let beta : EReal := sInf ((fun Y : SquareMatrix m => (tracePairing B Y : EReal)) '' dual)
    alpha = beta ∧ ∃ X : SquareMatrix n, X ∈ primal ∧ (tracePairing A X : EReal) = alpha)))
axiom ext_slater_s_theorem_for_semidefinite_programs_6515c10a : (open Statlib.Imported.DualRepresentations in (open scoped ComplexOrder in (∀ {n m : ℕ}
    (phi : SquareMatrix n →ₗ[ℂ] SquareMatrix m)
    (hPhi : ∀ X : SquareMatrix n, X.IsHermitian → (phi X).IsHermitian)
    (phiAdj : SquareMatrix m →ₗ[ℂ] SquareMatrix n)
    (hAdj : ∀ (X : SquareMatrix n) (Y : SquareMatrix m),
      Matrix.trace ((phi X).conjTranspose * Y) =
        Matrix.trace (X.conjTranspose * phiAdj Y))
    (A : SquareMatrix n) (B : SquareMatrix m)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hFinite :
      let alpha : EReal := sSup ((fun X : SquareMatrix n => (tracePairing A X : EReal)) ''
        {X : SquareMatrix n | X.PosSemidef ∧ phi X = B})
      alpha ≠ ⊥ ∧ alpha ≠ ⊤)
    (hStrict : ∃ Y : SquareMatrix m, Y.IsHermitian ∧ (phiAdj Y - A).PosDef),
    let primal : Set (SquareMatrix n) := {X | X.PosSemidef ∧ phi X = B}
    let dual : Set (SquareMatrix m) := {Y | Y.IsHermitian ∧ (phiAdj Y - A).PosSemidef}
    let alpha : EReal := sSup ((fun X : SquareMatrix n => (tracePairing A X : EReal)) '' primal)
    let beta : EReal := sInf ((fun Y : SquareMatrix m => (tracePairing B Y : EReal)) '' dual)
    alpha = beta ∧ ∃ X : SquareMatrix n, X ∈ primal ∧ (tracePairing A X : EReal) = alpha)))

