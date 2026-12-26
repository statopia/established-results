import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2671276295_4811bcd2_aaecb143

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
theorem lipschitz_positive_ae_deriv_monotone_79481039 : ∀ (τ c : ℝ → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hlip : ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |τ r₁ - τ r₂| ≤ K * |r₁ - r₂|)
    (hc : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c r)
    (hderiv : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt τ (c r) r),
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x ≤ y → τ x ≤ τ y := by
  /- @proof-region region.target-node.session.3b04db1a6ed193e4 begin -/
  intro τ c K hK hlip hc hderiv x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := fun r hr =>
    ⟨le_trans hx.1 hr.1, le_trans hr.2 hy.2⟩
  have hderiv_sub : ∀ᵐ r ∂(volume.restrict (Set.Icc x y)),
      HasDerivAt τ (c r) r :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hderiv
  have hderiv_nonneg :
      0 ≤ᶠ[ae (volume.restrict (Set.Icc x y))] deriv τ := by
    filter_upwards [hderiv_sub,
      MeasureTheory.ae_restrict_mem (measurableSet_Icc :
        MeasurableSet (Set.Icc x y))] with r hdr hr
    rw [hdr.deriv]
    exact le_of_lt (hc r (hsub hr))
  have hFTC : ∫ r in x..y, deriv τ r = τ y - τ x :=
    (lipschitz_interval_deriv_integral_eq_sub_4811bcd2 x y hxy τ K hK
      (fun s hs t ht => hlip s (hsub hs) t (hsub ht))).2
  have hint_nonneg : 0 ≤ ∫ r in x..y, deriv τ r :=
    intervalIntegral.integral_nonneg_of_ae_restrict hxy hderiv_nonneg
  linarith
  /- @proof-region region.target-node.session.3b04db1a6ed193e4 end -/

end Statlib.Imported

