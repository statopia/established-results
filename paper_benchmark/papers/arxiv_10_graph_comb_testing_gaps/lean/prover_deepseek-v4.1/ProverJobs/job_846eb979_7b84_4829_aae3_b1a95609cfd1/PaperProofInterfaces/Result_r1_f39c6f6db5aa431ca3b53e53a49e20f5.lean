import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_1
    (k : ℕ → ℕ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m) :
    IsStatisticalThreshold k (muStat k) ∧
      IsComputationalThreshold k (muComp k)
:= by
  /- @proof-region region.root.462562074ee9 begin -/
  have hk_poly' := hk_poly
  rcases hk_poly' with ⟨α, hα, c, hc, hk_lower⟩
  have hpos_both : ∀ᶠ m in atTop, 0 < muStat k m ∧ 0 < muComp k m := by
    filter_upwards [hk_lower, Filter.eventually_ge_atTop (1 : ℕ)] with m hlow hm1
    have hmpos_nat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    have hpowpos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmpos α
    have hlowpos : 0 < c * (m : ℝ) ^ α := mul_pos hc hpowpos
    have hkpos_real : (0 : ℝ) < (k m : ℝ) := lt_of_lt_of_le hlowpos hlow
    have hden : (0 : ℝ) < (k m : ℝ) ^ 2 := pow_pos hkpos_real 2
    have hratio : 0 < (m : ℝ) / (k m : ℝ) ^ 2 := div_pos hmpos hden
    have hsqrt : 0 < Real.sqrt (1 / (k m : ℝ)) :=
      Real.sqrt_pos.2 (div_pos (by norm_num) hkpos_real)
    constructor
    · simp only [muStat]
      exact lt_min hsqrt hratio
    · simp only [muComp]
      exact lt_min (by norm_num) hratio
  have hstat_pos : ∀ᶠ m in atTop, 0 < muStat k m :=
    hpos_both.mono fun _ hm => hm.1
  have hcomp_pos : ∀ᶠ m in atTop, 0 < muComp k m :=
    hpos_both.mono fun _ hm => hm.2
  constructor
  · refine ⟨hstat_pos, ?_⟩
    intro μ hμ
    constructor
    · intro hgg
      simpa [AchievesStrongDetection] using
        stat_upper_scan_average_02ecf187 k hk_poly hk_le μ hμ hgg
    · intro hll
      rintro ⟨Δ, hΔ⟩
      rcases hΔ with ⟨hΔtest, hΔstrong⟩
      exact (stat_lower_full_second_moment_988f2f43 k hk_poly hk_le μ hμ hll
        Δ hΔtest).2 hΔstrong
  · refine ⟨hcomp_pos, ?_⟩
    intro μ hμ
    constructor
    · intro hgg
      exact comp_upper_outlier_average_e72b78d3 k hk_poly hk_le μ hμ hgg
    · intro hll hcone
      exact hcone k μ hμ
        (low_degree_ahle_bound_3cfd61fc k μ hk_poly hk_le hμ hll)
  /- @proof-region region.root.462562074ee9 end -/

end Statlib.Imported

