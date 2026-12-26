import ZeroAssembly
open scoped BigOperators
namespace LipschitzNN
example {d J : ℕ} (Γ : ℝ) : (∏ p : ZeroPinnedIndex d J, 1 + zeroScale (1 : ℝ) p.1.1 * Γ) = 0 := by
  sorry
end LipschitzNN
