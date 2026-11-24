import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2851232268_70a9b5a2_7b2f6b1f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_342635520_af2d06c8_bc56f114


open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_124871735_c0d03ec6 : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E) (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k))
    (hLR : I_LR.Nonempty → 0 ≤ lamLR) (hSP : I_SP.Nonempty → 0 ≤ lamSP),
    (∀ A B : E,
        Rpen F lamLR lamSP I_LR I_SP (A + B)
          ≤ Rpen F lamLR lamSP I_LR I_SP A + Rpen F lamLR lamSP I_LR I_SP B) ∧
      (∀ (A B : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
        Rpen F lamLR lamSP I_LR I_SP ((1 - t) • A + t • B)
          ≤ (1 - t) * Rpen F lamLR lamSP I_LR I_SP A
            + t * Rpen F lamLR lamSP I_LR I_SP B) ∧
      (∀ (c : ℝ) (A : E), 0 ≤ c →
        Rpen F lamLR lamSP I_LR I_SP (c • A) = c * Rpen F lamLR lamSP I_LR I_SP A) ∧
      (∀ A : E, Rpen F lamLR lamSP I_LR I_SP (-A) = Rpen F lamLR lamSP I_LR I_SP A) ∧
      (∀ (A W : E) (t : ℝ), 0 < t → t < 1 →
        Rpen F lamLR lamSP I_LR I_SP (A + t • W)
          ≤ (1 - t) * Rpen F lamLR lamSP I_LR I_SP A
            + t * Rpen F lamLR lamSP I_LR I_SP (A + W)) ∧
      (∀ A B : E,
        Rpen F lamLR lamSP I_LR I_SP (A - B)
          ≤ Rpen F lamLR lamSP I_LR I_SP A + Rpen F lamLR lamSP I_LR I_SP B) := by
  /- @proof-region region.target-node.session.8ab988551bcb5c29 begin -/
  intro k E _ _ F lamLR lamSP I_LR I_SP hlamLR hlamSP
  have hRLR_add : ∀ A B : E,
      RLR F lamLR I_LR (A + B) ≤ RLR F lamLR I_LR A + RLR F lamLR I_LR B := by
    intro A B
    have hsum : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (A + B))
        ≤ ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A)
          + ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l B) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun l _ => by
        rw [map_add]
        exact Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le _ _)
    by_cases hlam : 0 ≤ lamLR
    · have h2 := mul_le_mul_of_nonneg_left hsum hlam
      simp only [RLR]
      calc lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (A + B)))
          ≤ lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A)
              + ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l B)) := h2
        _ = lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A))
              + lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l B)) := by
              ring
    · have hsumzero : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (A + B)) = 0 :=
        Finset.sum_eq_zero (fun l hl => absurd (hlamLR ⟨l, hl⟩) hlam)
      have h1zero : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A) = 0 :=
        Finset.sum_eq_zero (fun l hl => absurd (hlamLR ⟨l, hl⟩) hlam)
      have h3zero : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l B) = 0 :=
        Finset.sum_eq_zero (fun l hl => absurd (hlamLR ⟨l, hl⟩) hlam)
      simp only [RLR, hsumzero, h1zero, h3zero, mul_zero, add_zero, le_refl]
  have hRLR_smul : ∀ (c : ℝ) (A : E), 0 ≤ c →
      RLR F lamLR I_LR (c • A) = c * RLR F lamLR I_LR A := by
    intro c A hc
    have hsum : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (c • A))
        = ∑ l ∈ I_LR, c * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_smul]
      exact statopia_math_node_342635520_af2d06c8 c (F.unf l A) hc
    simp only [RLR]
    rw [hsum, ← Finset.mul_sum]
    ring
  have hrow_neg : ∀ {n : ℕ} (v : Fin n → ℝ), rowL2 (-v) = rowL2 v := by
    intro n v
    have hsq : ∑ j, ((-v) j) ^ 2 = ∑ j, v j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by simp)
    simp only [rowL2]
    rw [hsq]
  have hrow_smul : ∀ {n : ℕ} (c : ℝ) (v : Fin n → ℝ), 0 ≤ c →
      rowL2 (c • v) = c * rowL2 v := by
    intro n c v hc
    have hsq : ∑ j, (c * v j) ^ 2 = c ^ 2 * ∑ j, v j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    simp only [rowL2, Pi.smul_apply, smul_eq_mul]
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hRLR_neg : ∀ A : E, RLR F lamLR I_LR (-A) = RLR F lamLR I_LR A := by
    intro A
    have hsum : ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (-A))
        = ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l A) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_neg]
      exact Statlib.HighDim.MatrixRecovery.nuclearNorm_neg _
    simp only [RLR, hsum]
  have hrow_add : ∀ {n : ℕ} (u v : Fin n → ℝ), rowL2 (u + v) ≤ rowL2 u + rowL2 v := by
    intro n u v
    have hU : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hV : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hdot : ∑ j, u j * v j
        ≤ Real.sqrt (∑ j, u j ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by
      have hCS : (∑ j, u j * v j) ^ 2 ≤ (∑ j, u j ^ 2) * (∑ j, v j ^ 2) := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v
      have h1 : Real.sqrt ((∑ j, u j * v j) ^ 2)
          ≤ Real.sqrt ((∑ j, u j ^ 2) * (∑ j, v j ^ 2)) := Real.sqrt_le_sqrt hCS
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hU] at h1
      exact le_trans (le_abs_self _) h1
    have hexp : ∑ j, (u j + v j) ^ 2
        = (∑ j, u j ^ 2) + 2 * (∑ j, u j * v j) + (∑ j, v j ^ 2) := by
      have h1 : ∑ j, (u j + v j) ^ 2 = ∑ j, (u j ^ 2 + 2 * (u j * v j) + v j ^ 2) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSq : (Real.sqrt (∑ j, u j ^ 2) + Real.sqrt (∑ j, v j ^ 2)) ^ 2
        = (∑ j, u j ^ 2) + 2 * (Real.sqrt (∑ j, u j ^ 2) * Real.sqrt (∑ j, v j ^ 2))
            + (∑ j, v j ^ 2) := by
      rw [add_sq, Real.sq_sqrt hU, Real.sq_sqrt hV]
      ring
    have hkey : ∑ j, (u j + v j) ^ 2
        ≤ (Real.sqrt (∑ j, u j ^ 2) + Real.sqrt (∑ j, v j ^ 2)) ^ 2 := by
      rw [hexp, hSq]
      linarith
    have hrow : rowL2 (u + v) = Real.sqrt (∑ j, (u j + v j) ^ 2) := by
      simp only [rowL2]
      exact congrArg Real.sqrt (Finset.sum_congr rfl (fun j _ => by simp))
    rw [hrow]
    refine le_trans (Real.sqrt_le_sqrt hkey) ?_
    rw [Real.sqrt_sq (by positivity)]
    simp only [rowL2, le_refl]
  have hl21_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      l21Norm (A + B) ≤ l21Norm A + l21Norm B := by
    intro m n A B
    have h1 : ∑ i, rowL2 ((A + B) i) ≤ ∑ i, (rowL2 (A i) + rowL2 (B i)) :=
      Finset.sum_le_sum (fun i _ => hrow_add (A i) (B i))
    simp only [l21Norm]
    calc ∑ i, rowL2 ((A + B) i)
        ≤ ∑ i, (rowL2 (A i) + rowL2 (B i)) := h1
      _ = ∑ i, rowL2 (A i) + ∑ i, rowL2 (B i) := Finset.sum_add_distrib
  have hl21_smul : ∀ {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ c →
      l21Norm (c • A) = c * l21Norm A := by
    intro m n c A hc
    have h1 : ∑ i, rowL2 ((c • A) i) = ∑ i, c * rowL2 (A i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact hrow_smul c (A i) hc
    simp only [l21Norm]
    rw [h1, ← Finset.mul_sum]
  have hl21_neg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      l21Norm (-A) = l21Norm A := by
    intro m n A
    have h1 : ∑ i, rowL2 ((-A) i) = ∑ i, rowL2 (A i) :=
      Finset.sum_congr rfl (fun i _ => hrow_neg (A i))
    simp only [l21Norm]
    rw [h1]
  have hRSP_add : ∀ A B : E,
      RSP F lamSP I_SP (A + B) ≤ RSP F lamSP I_SP A + RSP F lamSP I_SP B := by
    intro A B
    have hsum : ∑ p ∈ I_SP, l21Norm (F.unf p (A + B))
        ≤ ∑ p ∈ I_SP, l21Norm (F.unf p A) + ∑ p ∈ I_SP, l21Norm (F.unf p B) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun p _ => by
        rw [map_add]
        exact hl21_add _ _)
    by_cases hlam : 0 ≤ lamSP
    · have h2 := mul_le_mul_of_nonneg_left hsum hlam
      simp only [RSP]
      calc lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p (A + B)))
          ≤ lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p A)
              + ∑ p ∈ I_SP, l21Norm (F.unf p B)) := h2
        _ = lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p A))
              + lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p B)) := by
              ring
    · have hsumzero : ∑ p ∈ I_SP, l21Norm (F.unf p (A + B)) = 0 :=
        Finset.sum_eq_zero (fun p hp => absurd (hlamSP ⟨p, hp⟩) hlam)
      have h1zero : ∑ p ∈ I_SP, l21Norm (F.unf p A) = 0 :=
        Finset.sum_eq_zero (fun p hp => absurd (hlamSP ⟨p, hp⟩) hlam)
      have h3zero : ∑ p ∈ I_SP, l21Norm (F.unf p B) = 0 :=
        Finset.sum_eq_zero (fun p hp => absurd (hlamSP ⟨p, hp⟩) hlam)
      simp only [RSP, hsumzero, h1zero, h3zero, mul_zero, add_zero, le_refl]
  have hRSP_smul : ∀ (c : ℝ) (A : E), 0 ≤ c →
      RSP F lamSP I_SP (c • A) = c * RSP F lamSP I_SP A := by
    intro c A hc
    have hsum : ∑ p ∈ I_SP, l21Norm (F.unf p (c • A))
        = ∑ p ∈ I_SP, c * l21Norm (F.unf p A) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul]
      exact hl21_smul c (F.unf p A) hc
    simp only [RSP]
    rw [hsum, ← Finset.mul_sum]
    ring
  have hRSP_neg : ∀ A : E, RSP F lamSP I_SP (-A) = RSP F lamSP I_SP A := by
    intro A
    have hsum : ∑ p ∈ I_SP, l21Norm (F.unf p (-A)) = ∑ p ∈ I_SP, l21Norm (F.unf p A) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_neg]
      exact hl21_neg _
    simp only [RSP, hsum]
  have h_add : ∀ A B : E,
      Rpen F lamLR lamSP I_LR I_SP (A + B)
        ≤ Rpen F lamLR lamSP I_LR I_SP A + Rpen F lamLR lamSP I_LR I_SP B := by
    intro A B
    have h1 := hRLR_add A B
    have h2 := hRSP_add A B
    simp only [Rpen]
    linarith
  have h_smul : ∀ (c : ℝ) (A : E), 0 ≤ c →
      Rpen F lamLR lamSP I_LR I_SP (c • A) = c * Rpen F lamLR lamSP I_LR I_SP A := by
    intro c A hc
    have h1 := hRLR_smul c A hc
    have h2 := hRSP_smul c A hc
    simp only [Rpen, h1, h2]
    ring
  have h_neg : ∀ A : E, Rpen F lamLR lamSP I_LR I_SP (-A) = Rpen F lamLR lamSP I_LR I_SP A := by
    intro A
    have h1 := hRLR_neg A
    have h2 := hRSP_neg A
    simp only [Rpen, h1, h2]
  have h_conv : ∀ (A B : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Rpen F lamLR lamSP I_LR I_SP ((1 - t) • A + t • B)
        ≤ (1 - t) * Rpen F lamLR lamSP I_LR I_SP A
            + t * Rpen F lamLR lamSP I_LR I_SP B := by
    intro A B t ht0 ht1
    have h1 : 0 ≤ 1 - t := by linarith
    have hstep : Rpen F lamLR lamSP I_LR I_SP ((1 - t) • A + t • B)
        ≤ Rpen F lamLR lamSP I_LR I_SP ((1 - t) • A)
            + Rpen F lamLR lamSP I_LR I_SP (t • B) := h_add _ _
    rw [h_smul (1 - t) A h1, h_smul t B ht0] at hstep
    linarith [hstep]
  refine ⟨h_add, h_conv, h_smul, h_neg, ?_, ?_⟩
  · intro A W t ht0 ht1
    have hpt : (1 - t) • A + t • (A + W) = A + t • W := by
      rw [smul_add, ← add_assoc, ← add_smul, show (1 - t) + t = 1 by ring, one_smul]
    rw [← hpt]
    exact h_conv A (A + W) t (le_of_lt ht0) (le_of_lt ht1)
  · intro A B
    rw [sub_eq_add_neg A B]
    calc Rpen F lamLR lamSP I_LR I_SP (A + -B)
        ≤ Rpen F lamLR lamSP I_LR I_SP A + Rpen F lamLR lamSP I_LR I_SP (-B) := h_add A (-B)
      _ = Rpen F lamLR lamSP I_LR I_SP A + Rpen F lamLR lamSP I_LR I_SP B := by rw [h_neg B]
  /- @proof-region region.target-node.session.8ab988551bcb5c29 end -/

end Statlib.Imported
