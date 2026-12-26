import IntermediateBridge

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

lemma card_thetaSlot {d : ℕ} (α : MultiIndex d) :
    Fintype.card (ThetaSlot α) = multiOrder α := by
  classical
  have ha : ∀ i, 1 ≤ alphaActiveOrder α i :=
    fun i => alphaActiveEquiv_is_active α i
  have hcard :
      Fintype.card (ThetaSlot α) =
        alphaQ α + ∑ i : Fin (alphaQ α), (alphaActiveOrder α i - 1) := by
    simp [ThetaSlot, Fintype.card_sum, Fintype.card_sigma]
  calc
    Fintype.card (ThetaSlot α)
        = alphaQ α + ∑ i : Fin (alphaQ α), (alphaActiveOrder α i - 1) := hcard
    _ = ∑ i : Fin (alphaQ α), (1 + (alphaActiveOrder α i - 1)) := by
          rw [Finset.sum_add_distrib]
          simp
    _ = ∑ i : Fin (alphaQ α), alphaActiveOrder α i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact Nat.add_sub_of_le (ha i)
    _ = multiOrder α := (multiOrder_eq_sum_activeOrder α).symm

lemma intermediateCoeff_factor_pos {d : ℕ} {s : ℝ} (α : MultiIndex d)
    (J : ℕ) (σ : Fin (alphaM α) → Option (Fin J)) :
    0 < (((2 : ℝ) ^ (alphaQ α))⁻¹) * (intermediateH J) ^ (multiOrder α : ℝ) /
      intermediateScale s α σ := by
  have hnum : 0 < (((2 : ℝ) ^ (alphaQ α))⁻¹) *
      (intermediateH J) ^ (multiOrder α : ℝ) := by
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (intermediateH_pos J) _)
  exact div_pos hnum (intermediateScale_pos α σ)

lemma intermediateEnvelope_eq_zero_iff_detailMax_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    intermediateEnvelope α f J s η σ ε = 0 ↔
      detailMax α f η σ ε = 0 := by
  unfold intermediateEnvelope
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left
      (intermediateCoeff_factor_pos (s := s) α J σ).ne'
  · intro h
    simp [h]

lemma detailCoeff_eq_zero_of_envelope_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hA : intermediateEnvelope α f J s η σ ε = 0)
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    detailCoeff α f (2 ^ J) η σ ε k b = 0 := by
  have hmax : detailMax α f η σ ε = 0 :=
    (intermediateEnvelope_eq_zero_iff_detailMax_eq_zero (s := s) α f η σ ε).mp hA
  have habs : |detailCoeff α f (2 ^ J) η σ ε k b| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    calc
      |detailCoeff α f (2 ^ J) η σ ε k b|
          ≤ detailMax α f η σ ε := le_detailMax α f η σ ε k b
      _ = 0 := hmax
  exact abs_eq_zero.mp habs

lemma intermediateCoeff_eq_zero_of_envelope_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hA : intermediateEnvelope α f J s η σ ε = 0)
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    intermediateCoeff α f J s η σ ε k b = 0 := by
  unfold intermediateCoeff
  rw [detailCoeff_eq_zero_of_envelope_eq_zero α f η σ ε hA k b, mul_zero]

lemma intermediateScannerCoeff_eq_zero_of_envelope_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (hA : intermediateEnvelope α f J s η σ ε = 0)
    (a : Scan.OuterCell (intermediateCrossLev α σ hq))
    (a0 : Scan.InnerCell (intermediateCrossLev α σ hq)) :
    intermediateScannerCoeff α f s η σ ε hq a a0 = 0 := by
  classical
  unfold intermediateScannerCoeff
  exact intermediateCoeff_eq_zero_of_envelope_eq_zero α f η σ ε hA _ _

lemma crossDetailValue_eq_zero_of_envelope_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (hA : intermediateEnvelope α f J s η σ ε = 0)
    (x : E d) :
    Scan.crossDetailValue (intermediateCrossLev α σ hq)
      (intermediateScannerCoeff α f s η σ ε hq)
      (intermediateEnvelope α f J s η σ ε)
      (intermediateCrossPoint α σ hq x) = 0 := by
  have hA0 : intermediateEnvelope α f J s η σ ε = 0 := hA
  unfold Scan.crossDetailValue
  rw [hA0]
  unfold Scan.scanReadoutVal
  simp

lemma ULambda_eq_zero_of_envelope_eq_zero {d J : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hA : intermediateEnvelope α f J s η σ ε = 0) (x : E d) :
    ULambda α f (2 ^ J) η σ ε x = 0 := by
  classical
  unfold ULambda
  have hzero : (∑ k : Fin (alphaQ α) → Fin (2 ^ J), ∑ b : DetailCell σ,
      detailCoeff α f (2 ^ J) η σ ε k b *
        activeProduct α (2 ^ J) k (alphaActiveVec α x) *
        detailProduct σ b (alphaInactiveVec α x)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _
    refine Finset.sum_eq_zero ?_
    intro b _
    rw [detailCoeff_eq_zero_of_envelope_eq_zero α f η σ ε hA k b, zero_mul, zero_mul]
  rw [hzero]
  ring

end LipschitzNN
