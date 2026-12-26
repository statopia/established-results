import StochasticModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

#check TopologicalSpace.denseSeq
#check TopologicalSpace.denseRange_denseSeq
#check measurable_of_countable
#check measurable_find
#check Measurable.find
#check Continuous.lassoObj
#check continuous_lassoObj
#check ContinuousLinearMap.continuous_of_finiteDimensional
#check LinearMap.continuous_of_finiteDimensional
#check Matrix.toEuclideanLin
#check IsCompact.exists_isMinOn
#check IsCompact.tendsto_subseq
#check Metric.tendsto_atTop
#check tendsto_iff_seq_tendsto
#check tendsto_atTop
#check Filter.Tendsto.eventually
#check tendsto_natCast_atTop_atTop
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check one_div
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check Tendsto.inv_tendsto_atTop
#check tendsto_inv_atTop_zero
#check Metric.continuousAt_iff
#check continuousAt_iff_continuous_norm
#check Filter.Tendsto.const_mul
#check eventually_atTop
#check Filter.Eventually.exists
#check exists_nat_gt
#check Real.sq_sqrt
#check sq_le_sq₀
#check norm_sq_eq_inner
#check midpoint
#check convex_iff_pairwise_pos
#check l1Norm
#check lassoObj
#check lassoObj_ge_lam_norm
#check lassoObj_zero
#check exists_lasso_minimizer

end
end LassoFDR
