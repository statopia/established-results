import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1155299227_710199d0_26980392
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_2826624764_e1dfb00b_613aa1d5

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_tilt_integral_eq_cosh_rpow_a4533328 : ∀ (b psi : ℝ) (hb : 0 < b),
    polyaGammaTiltIntegral b psi =
      Real.rpow (Real.cosh (psi / 2)) (-b) := by
  /- @proof-region region.target-node.session.df6616976d913b9d begin -/
  intro b psi hb
  have hmg := zero_tilt_integral_as_mg_expectation_710199d0 b psi hb
  have hlaplace := polya_gamma_zero_tilt_laplace_transform_e1dfb00b b psi hb
  exact hmg.trans hlaplace
  /- @proof-region region.target-node.session.df6616976d913b9d end -/

end Statlib.Imported
