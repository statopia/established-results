import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_2444471136_e47a9f05_c9168d76

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739
open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_4119645760_0e966e2b : ∀ (c t : ℝ) (hc : 0 ≤ c) (Θ : Net)
    (hD : Θ.D = 1) (hp0 : Θ.p 0 = 2) (hp1 : Θ.p 1 = 4)
    (hW : ∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
      Θ.W 0 i j =
        (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
         else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
         else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
         else (if (j : ℕ) = 0 then (0 : ℝ) else -c)))
    (hb : ∀ (i : Fin (Θ.p 1)),
      Θ.b 0 i =
        (if (i : ℕ) = 0 then (0 : ℝ)
         else if (i : ℕ) = 1 then (0 : ℝ)
         else if (i : ℕ) = 2 then -(c * t) else c * t)),
    ssnpFactor Θ 0 ≤ Real.sqrt (1 + c ^ 2) := by
  /- @proof-region region.target-node.session.ebcc5ea08c49312c begin -/
  intro c t hc Θ hD hp0 hp1 hW hb
  rw [ssnpFactor]
  refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro r ⟨I, hI, J, hJ, rfl⟩
  have hI1 : I ∈ admFamily Θ 1 := hI
  have hJ0 : J = Finset.univ := by
    simpa only [admFamily, Set.mem_singleton_iff] using hJ
  rw [hJ0]
  have hD0 : (0 : ℕ) ≠ Θ.D := by omega
  have hIadm : I ∈ admissible (Θ.W 0) (Θ.b 0) := by
    simpa only [admFamily, if_neg hD0] using hI1
  exact statopia_math_node_2444471136_e47a9f05 c t hc Θ hD hp0 hp1 hW hb I hIadm
  /- @proof-region region.target-node.session.ebcc5ea08c49312c end -/

end Statlib.Imported

