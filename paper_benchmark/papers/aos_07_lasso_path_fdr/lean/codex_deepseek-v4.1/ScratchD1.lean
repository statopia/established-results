import AppendixB5
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator
namespace LassoFDR
noncomputable section

example (x y : ℝ) : inner ℝ x y = y * x := by
  simp

example (x y : ℝ) : inner ℝ x y = x * y := by
  rw [real_inner_comm]; simp

example (x y : ℝ) (h : 0 ≤ x * y) : 0 ≤ inner ℝ y x := by
  simpa using h

end
end LassoFDR
