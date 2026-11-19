import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2417204781_14747845_54543b68

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3361588898_b8fc09a4 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (G : (Fin d → ℝ) → ℝ) (k : Fin d) (L : List (Fin d))
    (h1 : ∀ (M : List (Fin d)), M <:+ L → ∀ y ∈ unitCube d,
      DifferentiableWithinAt ℝ (List.foldr coordDerivWithin G M) (unitCube d) y)
    (h2 : ∀ (M : List (Fin d)), M <:+ L → M.length < L.length → ∀ y ∈ unitCube d,
      DifferentiableWithinAt ℝ (coordDerivWithin k (List.foldr coordDerivWithin G M))
        (unitCube d) y)
    (h3 : ∀ (M : List (Fin d)) (j : Fin d), (j :: M) <:+ L → ∀ y ∈ unitCube d,
      ContinuousWithinAt
        (coordDerivWithin k (coordDerivWithin j (List.foldr coordDerivWithin G M)))
        (unitCube d) y),
    ∀ y ∈ unitCube d,
      coordDerivWithin k (List.foldr coordDerivWithin G L) y
        = List.foldr coordDerivWithin (coordDerivWithin k G) L y := by
  /- @proof-region region.target-node.session.9236c4c3424cd3d5 begin -/
  intro d hd G k L
  induction L with
  | nil =>
    intro h1 h2 h3 y hy
    rfl
  | cons j L' ih =>
    intro h1 h2 h3 y hy
    change coordDerivWithin k (coordDerivWithin j (List.foldr coordDerivWithin G L')) y
        = coordDerivWithin j (List.foldr coordDerivWithin (coordDerivWithin k G) L') y
    have hL' : L' <:+ (j :: L') := ⟨[j], rfl⟩
    have hIH : ∀ z ∈ unitCube d,
        coordDerivWithin k (List.foldr coordDerivWithin G L') z
          = List.foldr coordDerivWithin (coordDerivWithin k G) L' z :=
      ih (fun M hM => h1 M (hM.trans hL'))
         (fun M hM hlen =>
           h2 M (hM.trans hL') (lt_trans hlen (Nat.lt_succ_self L'.length)))
         (fun M j' hM => h3 M j' (hM.trans hL'))
    have hEqOn : Set.EqOn (coordDerivWithin k (List.foldr coordDerivWithin G L'))
        (List.foldr coordDerivWithin (coordDerivWithin k G) L') (unitCube d) :=
      fun z hz => hIH z hz
    have hfd : fderivWithin ℝ (coordDerivWithin k (List.foldr coordDerivWithin G L'))
          (unitCube d) y
        = fderivWithin ℝ (List.foldr coordDerivWithin (coordDerivWithin k G) L')
          (unitCube d) y :=
      fderivWithin_congr hEqOn (hIH y hy)
    by_cases hjk : j = k
    · rw [hjk]
      exact congrArg (fun (l : (Fin d → ℝ) →L[ℝ] ℝ) => l (Pi.single k 1)) hfd
    · have hcl := statopia_math_node_2417204781_14747845 d hd
          (List.foldr coordDerivWithin G L') j k hjk
          (fun x hx => h1 L' hL' x hx)
          (fun x hx => h1 (j :: L') ⟨[], rfl⟩ x hx)
          (fun x hx => h2 L' hL' (Nat.lt_succ_self L'.length) x hx)
          (fun x hx => h3 L' j ⟨[], rfl⟩ x hx) y hy
      have hcongr :
          coordDerivWithin j (coordDerivWithin k (List.foldr coordDerivWithin G L')) y
            = coordDerivWithin j (List.foldr coordDerivWithin (coordDerivWithin k G) L') y :=
        congrArg (fun (l : (Fin d → ℝ) →L[ℝ] ℝ) => l (Pi.single j 1)) hfd
      rw [← hcl]
      exact hcongr
  /- @proof-region region.target-node.session.9236c4c3424cd3d5 end -/

end
end Statlib.Imported

