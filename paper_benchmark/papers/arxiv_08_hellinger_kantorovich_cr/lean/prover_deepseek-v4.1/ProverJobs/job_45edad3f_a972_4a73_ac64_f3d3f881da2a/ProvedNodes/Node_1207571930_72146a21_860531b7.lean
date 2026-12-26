import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem convolution_smooth_compact_support_72146a21 : ∀ (d n : ℕ) (hn : 0 < n)
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K)
    (hK_supp : HasCompactSupport K)
    (rho : (Fin n → DataSpace d) → ℝ)
    (hrho_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho)
    (hrho_supp : HasCompactSupport rho)
    (phi : (Fin n → DataSpace d) → ℝ)
    (hphi : ∀ x : Fin n → DataSpace d,
      phi x = ∫ w : Fin n → DataSpace d,
        K (x - w) * rho w ∂(volume : Measure (Fin n → DataSpace d))),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi := by
  /- @proof-region region.target-node.session.437d91bd9d105ba2 begin -/
  intro d n hn K hK_lip hK_supp rho hrho_smooth hrho_supp phi hphi
  have hK_cont : Continuous K := hK_lip.continuous
  have hphi_eq :
      phi = convolution rho K (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    rw [hphi x]
    simp [MeasureTheory.convolution_def, mul_comm]
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi := by
    rw [hphi_eq]
    exact hrho_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      hrho_smooth hK_cont.locallyIntegrable
  refine ⟨hcd, ?_⟩
  rw [hphi_eq]
  exact hrho_supp.convolution (ContinuousLinearMap.mul ℝ ℝ) hK_supp
  /- @proof-region region.target-node.session.437d91bd9d105ba2 end -/

end Statlib.Imported

