import ZeroAssembly
open LipschitzNN
lemma zl_irrel {d J : ℕ} (σ : Fin d → Option (Fin J))
    (h1 h2 : 1 ≤ (activeList σ).length) : zeroLev σ h1 = zeroLev σ h2 := by
  unfold zeroLev
  rfl
