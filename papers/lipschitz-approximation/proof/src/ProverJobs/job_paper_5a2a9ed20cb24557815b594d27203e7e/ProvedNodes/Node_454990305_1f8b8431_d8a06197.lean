import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_1139438771_d1304e0d_fa892248
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_1235169016_83866448_0d72800f
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3149717691_e9e8c064_39fe4231
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3436995442_703fef74_d416e31d

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_454990305_1f8b8431 : ∀ (D : ℕ) (hD : 1 ≤ D),
    ∃ Θ : FNN,
      Θ.H = D ∧
      Θ.p 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3) ∧
      Θ.p (D + 1) = 1 ∧
      (∀ ℓ : ℕ, D + 1 ≤ ℓ → Θ.p ℓ = 1) ∧
      (∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
        Θ.W 0 i j =
          (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1)) ∧
      (∀ (i : Fin (Θ.p 1)),
        Θ.b 0 i =
          (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0)) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
        ∀ (i : Fin (Θ.p (ℓ + 1))) (j : Fin (Θ.p ℓ)),
        Θ.W ℓ i j =
          (if (i : ℕ) = 0 then
            (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
          else if (i : ℕ) = 1 then
            (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
          else
            (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
             else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1))) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (Θ.p (ℓ + 1))),
        Θ.b ℓ i =
          (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
           else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
           else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)) ∧
      (∀ (i : Fin (Θ.p (D + 1))) (j : Fin (Θ.p D)),
        Θ.W D i j =
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1)) ∧
      (∀ (i : Fin (Θ.p (D + 1))), Θ.b D i = -((2 : ℝ) ^ (-(D : ℤ))) ^ 2) ∧
      (∀ ℓ : ℕ, ℓ ≤ D + 1 → Θ.p ℓ ≤ 3) ∧
      (∀ i : ℕ, i ≤ D - 1 →
        (∀ I ∈ Θ.Ical (i + 1),
          I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) ∨
          I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∧
        (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) =>
            (k : ℕ) = 0 ∨ (k : ℕ) = 2)) ∈ Θ.Ical (i + 1) ∧
        (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) =>
            (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∈ Θ.Ical (i + 1)) ∧
      ssnpNorm Θ 0 =
        max
          (opNorm (subMat (Θ.W 0)
            (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
            Finset.univ))
          (opNorm (subMat (Θ.W 0)
            (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
            Finset.univ)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D - 1 →
        ssnpNorm Θ i =
          max
            (max
              (opNorm (subMat (Θ.W i)
                (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
                (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
              (opNorm (subMat (Θ.W i)
                (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
                (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))
            (max
              (opNorm (subMat (Θ.W i)
                (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
                (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
              (opNorm (subMat (Θ.W i)
                (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
                (Finset.univ.filter (fun k : Fin (Θ.p i) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))) ∧
      ssnpNorm Θ D =
        max
          (opNorm (subMat (Θ.W D)
            (Finset.univ.filter (fun k : Fin (Θ.p (D + 1)) => (k : ℕ) = 0))
            (Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
          (opNorm (subMat (Θ.W D)
            (Finset.univ.filter (fun k : Fin (Θ.p (D + 1)) => (k : ℕ) = 0))
            (Finset.univ.filter (fun k : Fin (Θ.p D) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))) := by
  /- @proof-region region.target-node.session.5d0924c35c3bd417 begin -/
  intro D hD
  obtain ⟨Θ, hH, hp0, hpi, hpD1, hpℓ, hW0, hb0, hWℓ, hbℓ, hWD, hbD, hp3⟩ :=
    statopia_math_node_3436995442_703fef74 D hD
  refine ⟨Θ, hH, hp0, hpi, hpD1, hpℓ, hW0, hb0, hWℓ, hbℓ, hWD, hbD, hp3, ?_, ?_⟩
  · intro i hi
    exact statopia_math_node_3149717691_e9e8c064 D hD Θ hH hp0 hpi hW0 hb0 hWℓ hbℓ i hi
  · exact statopia_math_node_1139438771_d1304e0d D hD Θ hH hpD1
      (fun j hj => statopia_math_node_3149717691_e9e8c064 D hD Θ hH hp0 hpi hW0 hb0 hWℓ hbℓ j hj)
  /- @proof-region region.target-node.session.5d0924c35c3bd417 end -/

end Statlib.Imported
end

