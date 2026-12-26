import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1207571930_72146a21_860531b7
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1908028343_2d0357ea_f7ae6f37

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
theorem convolution_smooth_compact_slice_deriv_e725c6c6 : ∀ (d n : ℕ) (hn : 0 < n)
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K)
    (hK_supp : HasCompactSupport K)
    (DK : (Fin n → DataSpace d) → Fin n → DataSpace d)
    (hDK : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ i : Fin n, ∀ a : Fin d,
        DK x i a =
          pderiv (fun y : DataSpace d => K (Function.update x i y)) (x i) a)
    (rho : (Fin n → DataSpace d) → ℝ)
    (hrho : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho ∧ HasCompactSupport rho)
    (phi : (Fin n → DataSpace d) → ℝ)
    (hphi : ∀ x : Fin n → DataSpace d,
      phi x = ∫ w : Fin n → DataSpace d,
        K (x - w) * rho w ∂(volume : Measure (Fin n → DataSpace d))),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧
      HasCompactSupport phi ∧
      ∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d => phi (Function.update x i y)) (x i) a =
          ∫ w : Fin n → DataSpace d,
            DK (x - w) i a * rho w ∂(volume : Measure (Fin n → DataSpace d)) := by
  /- @proof-region region.target-node.session.8b9a38cbd4fd1539 begin -/
  intro d n hn K hK_lip hK_supp DK hDK rho hrho phi hphi
  have h12 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi :=
    convolution_smooth_compact_support_72146a21 d n hn K hK_lip hK_supp
      rho hrho.1 hrho.2 phi hphi
  have h3 : ∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => phi (Function.update x i y)) (x i) a =
        ∫ w : Fin n → DataSpace d,
          DK (x - w) i a * rho w ∂(volume : Measure (Fin n → DataSpace d)) :=
    convolution_slice_deriv_identity_2d0357ea d n hn K hK_lip hK_supp
      DK hDK rho hrho.1 hrho.2 phi hphi
  exact ⟨h12.1, h12.2, h3⟩
  /- @proof-region region.target-node.session.8b9a38cbd4fd1539 end -/

end Statlib.Imported

