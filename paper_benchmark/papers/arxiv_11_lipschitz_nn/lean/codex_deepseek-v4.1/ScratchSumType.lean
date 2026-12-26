import IntermediateBridge
import ZeroOrderFinal

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators Classical

namespace LipschitzNN

lemma test_sum_type
    {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s) :
    (∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
      ∑ σ : Fin (alphaM α) → Option (Fin J),
        ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
          ∑ _τ : ThetaBranch α,
            intermediateEnvelope α f J s η.1 σ ε) ≤
      (2 : ℝ) ^ (2 * d) * zeroPinnedWeightSumConst d (zeroEta d s) := by
  classical
  let q := alphaQ α
  let m := alphaM α
  let B := (2 : ℝ) ^ (d - q)
  let Q := zeroPinnedWeightSumConst d (zeroEta d s)
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact zeroEnvelopeSumConst_nonneg hd hs
  sorry

end LipschitzNN
