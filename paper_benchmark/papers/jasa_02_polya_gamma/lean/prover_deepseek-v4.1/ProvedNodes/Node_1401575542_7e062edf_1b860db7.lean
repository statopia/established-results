import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3056910976_d3882c3d_d51bebbc
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_712027387_d8e254c6_ddd16f6d
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_absolutely_continuous_and_support_7e062edf : ∀ (b : ℝ) (hb : 0 < b),
    (polyaGammaMeasure b 0) ≪ (volume : Measure ℝ) ∧
      (polyaGammaMeasure b 0) (Set.Iic (0 : ℝ)) = 0 := by
  /- @proof-region region.target-node.session.fb3d5d1dcd319825 begin -/
  intro b hb
  constructor
  · exact polya_gamma_zero_absolutely_continuous_d3882c3d b hb
  · exact polya_gamma_zero_support_nonpositive_d8e254c6 b hb
  /- @proof-region region.target-node.session.fb3d5d1dcd319825 end -/

end Statlib.Imported
