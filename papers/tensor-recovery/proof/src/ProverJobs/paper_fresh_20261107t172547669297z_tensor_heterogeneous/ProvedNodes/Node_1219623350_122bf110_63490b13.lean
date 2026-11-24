import Statlib.HighDim.Concentration.HansonWright
import Statlib.HighDim.MatrixAnalysis.FrobeniusNormSvdRelation
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Statlib.HighDim.Vocabulary.Norms
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_157761670_67255614_11a17685

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1219623350_122bf110 : ∀ (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (Sigma : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ)
    (hArank : Matrix.rank A = r)
    (hAfact : A = U * Sigma * Matrix.transpose V)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (hSigmaDiag : ∀ i j : Fin r, i ≠ j → Sigma i j = 0)
    (hSigmaNonneg : ∀ i : Fin r, 0 ≤ Sigma i i),
    (∀ D : Matrix (Fin m) (Fin n) ℝ,
      U * Matrix.transpose U * D + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)
          + (1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V) = D ∧
      Matrix.rank
          (U * Matrix.transpose U * D
            + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)) ≤
        2 * r ∧
      Statlib.HighDim.Vocabulary.nuclearNorm
          (U * Matrix.transpose U * D
            + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)) ≤
        Real.sqrt (2 * (r : ℝ)) *
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm
            (U * Matrix.transpose U * D
              + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)) ∧
      Real.sqrt (2 * (r : ℝ)) *
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm
            (U * Matrix.transpose U * D
              + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)) ≤
        Real.sqrt (2 * (r : ℝ)) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm D) ∧
    (∀ Delta : Matrix (Fin m) (Fin n) ℝ,
      ∃ H : Matrix (Fin m) (Fin n) ℝ,
        Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 ∧
        Statlib.HighDim.MatrixAnalysis.traceInner H A =
          Statlib.HighDim.Vocabulary.nuclearNorm A ∧
        Statlib.HighDim.MatrixAnalysis.traceInner H Delta ≥
          -Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta +
            Statlib.HighDim.Vocabulary.nuclearNorm
              ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) ∧
        ∀ D : Matrix (Fin m) (Fin n) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner H D ≤
            Statlib.HighDim.Vocabulary.nuclearNorm (A + D) -
              Statlib.HighDim.Vocabulary.nuclearNorm A) := by
  /- @proof-region region.target-node.session.98ea5cf5d799b959 begin -/
  intro m n r A U Sigma V hArank hAfact hUorth hVorth hSigmaDiag hSigmaNonneg
  refine ⟨?_, ?_⟩
  · intro D
    have hdecomp :
        (U * Matrix.transpose U * D
            + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V))
          + ((1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V)) = D := by
      have h1 : (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)
            + (1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V)
            = (1 - U * Matrix.transpose U) * D := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have h2 : U * Matrix.transpose U * D + (1 - U * Matrix.transpose U) * D = D := by
        rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
      calc (U * Matrix.transpose U * D
              + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V))
            + ((1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V))
          = U * Matrix.transpose U * D
              + ((1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)
                + (1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V)) :=
            add_assoc _ _ _
        _ = U * Matrix.transpose U * D + (1 - U * Matrix.transpose U) * D := by rw [h1]
        _ = D := h2
    have hrank :
        (U * Matrix.transpose U * D
            + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)).rank ≤ 2 * r := by
      set UD : Matrix (Fin r) (Fin n) ℝ := Matrix.transpose U * D with hUD
      set QDV : Matrix (Fin m) (Fin r) ℝ := (1 - U * Matrix.transpose U) * D * V with hQDV
      set L : Matrix (Fin m) (Fin r ⊕ Fin r) ℝ :=
        Matrix.of (fun i k => Sum.elim (fun a => U i a) (fun a => QDV i a) k) with hL
      set Rt : Matrix (Fin r ⊕ Fin r) (Fin n) ℝ :=
        Matrix.of (fun k j => Sum.elim (fun a => UD a j) (fun a => V j a) k) with hRt
      have hfac : U * Matrix.transpose U * D
            + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V) = L * Rt := by
        rw [hL, hRt, Matrix.mul_assoc U (Matrix.transpose U) D,
          ← Matrix.mul_assoc ((1 - U * Matrix.transpose U) * D) V (Matrix.transpose V)]
        rw [← hQDV, ← hUD]
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply]
      calc (U * Matrix.transpose U * D
              + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)).rank
          = (L * Rt).rank := by rw [hfac]
        _ ≤ L.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin r ⊕ Fin r) := Matrix.rank_le_card_width _
        _ = 2 * r := by simp [Fintype.card_sum, two_mul]
    have hnuc :
        Statlib.HighDim.Vocabulary.nuclearNorm
            (U * Matrix.transpose U * D
              + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V))
          ≤ Real.sqrt (2 * (r : ℝ)) *
              Statlib.HighDim.MatrixAnalysis.frobeniusNorm
                (U * Matrix.transpose U * D
                  + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V)) :=
      Statlib.HighDim.MatrixRecovery.nuclearNorm_le_sqrt_two_mul_rank_mul_frobenius_of_rank_le hrank
    refine ⟨hdecomp, hrank, hnuc, ?_⟩
    have hFr : ∀ X : Matrix (Fin m) (Fin n) ℝ,
        Statlib.HighDim.MatrixAnalysis.frobeniusNorm X ^ 2
          = Statlib.HighDim.Vocabulary.frobeniusNormSq X := by
      intro X
      rw [show Statlib.HighDim.MatrixAnalysis.frobeniusNorm X
            = Real.sqrt (Statlib.HighDim.Vocabulary.frobeniusNormSq X) from rfl,
        Real.sq_sqrt (Statlib.HighDim.Concentration.frobeniusNormSq_nonneg X)]
    have hPidem : (U * Matrix.transpose U) * (U * Matrix.transpose U)
        = U * Matrix.transpose U := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose U) U (Matrix.transpose U), hUorth,
        Matrix.one_mul]
    have hRidem : (V * Matrix.transpose V) * (V * Matrix.transpose V)
        = V * Matrix.transpose V := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose V) V (Matrix.transpose V), hVorth,
        Matrix.one_mul]
    have hPQ : (U * Matrix.transpose U) * (1 - U * Matrix.transpose U) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
    have hRxR : (1 - V * Matrix.transpose V) * (V * Matrix.transpose V) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hRidem, sub_self]
    have key : ∀ (X Y : Matrix (Fin m) (Fin n) ℝ),
        (Matrix.transpose (U * Matrix.transpose U * X
            + (1 - U * Matrix.transpose U) * X * (V * Matrix.transpose V))
          * ((1 - U * Matrix.transpose U) * Y * (1 - V * Matrix.transpose V))).trace = 0 := by
      intro X Y
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      have h1 : (Matrix.transpose (U * Matrix.transpose U * X)
            * ((1 - U * Matrix.transpose U) * Y * (1 - V * Matrix.transpose V))).trace = 0 := by
        simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U (Matrix.transpose U)
            ((1 - U * Matrix.transpose U) * (Y * (1 - V * Matrix.transpose V))),
          ← Matrix.mul_assoc (U * Matrix.transpose U) (1 - U * Matrix.transpose U)
            (Y * (1 - V * Matrix.transpose V)), hPQ]
        simp
      have h2 : (Matrix.transpose ((1 - U * Matrix.transpose U) * X * (V * Matrix.transpose V))
            * ((1 - U * Matrix.transpose U) * Y * (1 - V * Matrix.transpose V))).trace = 0 := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V (Matrix.transpose V)
            (Matrix.transpose X * (1 - U * Matrix.transpose U)),
          ← Matrix.mul_assoc (1 - V * Matrix.transpose V) (V * Matrix.transpose V)
            (Matrix.transpose X * (1 - U * Matrix.transpose U)), hRxR]
        simp
      rw [h1, h2, add_zero]
    set S : Matrix (Fin m) (Fin n) ℝ := U * Matrix.transpose U * D
      + (1 - U * Matrix.transpose U) * D * (V * Matrix.transpose V) with hS
    set N : Matrix (Fin m) (Fin n) ℝ :=
      (1 - U * Matrix.transpose U) * D * (1 - V * Matrix.transpose V) with hN
    have hDN : S + N = D := by
      rw [hS, hN]
      exact hdecomp
    have hcross : (Matrix.transpose S * N).trace = 0 := by
      rw [hS, hN]
      exact key D D
    have hcross' : (Matrix.transpose N * S).trace = 0 := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hcross]
    have hnn : 0 ≤ (Matrix.transpose N * N).trace := by
      rw [(Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation N).2.2]
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity))
    have hexp : (Matrix.transpose (S + N) * (S + N)).trace
        = (Matrix.transpose S * S).trace + (Matrix.transpose S * N).trace
          + (Matrix.transpose N * S).trace + (Matrix.transpose N * N).trace := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      ring
    have htr : (Matrix.transpose S * S).trace ≤ (Matrix.transpose D * D).trace := by
      rw [← hDN, hexp, hcross, hcross']
      linarith
    have hFS : Statlib.HighDim.MatrixAnalysis.frobeniusNorm S
        ≤ Statlib.HighDim.MatrixAnalysis.frobeniusNorm D := by
      apply Statlib.HighDim.MatrixRecovery.frobeniusNorm_le_of_sq_le
      rw [hFr S, hFr D, Statlib.HighDim.MatrixAnalysis.frobSq_eq_trace S,
        Statlib.HighDim.MatrixAnalysis.frobSq_eq_trace D]
      exact htr
    exact mul_le_mul_of_nonneg_left hFS (Real.sqrt_nonneg _)
  · intro Delta
    have hsym : ∀ (P Q : Matrix (Fin m) (Fin n) ℝ),
        Statlib.HighDim.MatrixAnalysis.traceInner P Q
          = Statlib.HighDim.MatrixAnalysis.traceInner Q P := by
      intro P Q
      show (Matrix.transpose P * Q).trace = (Matrix.transpose Q * P).trace
      rw [← Matrix.trace_transpose (Matrix.transpose Q * P), Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hadd : ∀ (P Q : Matrix (Fin m) (Fin n) ℝ),
        Statlib.HighDim.MatrixAnalysis.traceInner P (A + Q)
          = Statlib.HighDim.MatrixAnalysis.traceInner P A
            + Statlib.HighDim.MatrixAnalysis.traceInner P Q := by
      intro P Q
      show (Matrix.transpose P * (A + Q)).trace
        = (Matrix.transpose P * A).trace + (Matrix.transpose P * Q).trace
      rw [Matrix.mul_add, Matrix.trace_add]
    have htwo : ∀ (H : Matrix (Fin m) (Fin n) ℝ),
        Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 →
        Statlib.HighDim.MatrixAnalysis.traceInner H A
          = Statlib.HighDim.Vocabulary.nuclearNorm A →
        ∀ D : Matrix (Fin m) (Fin n) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner H D
            ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + D)
              - Statlib.HighDim.Vocabulary.nuclearNorm A := by
      intro H hH hHA D
      have h2 : Statlib.HighDim.MatrixAnalysis.traceInner (A + D) H
          ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + D) := by
        have hn : (0 : ℝ) ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + D) :=
          (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg (A + D)).1
        calc Statlib.HighDim.MatrixAnalysis.traceInner (A + D) H
            ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + D)
                * Statlib.HighDim.MatrixAnalysis.opNorm H :=
              Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op (A + D) H
          _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + D) * 1 :=
              mul_le_mul_of_nonneg_left hH hn
          _ = Statlib.HighDim.Vocabulary.nuclearNorm (A + D) := mul_one _
      have h3 : Statlib.HighDim.MatrixAnalysis.traceInner H D
          = Statlib.HighDim.MatrixAnalysis.traceInner (A + D) H
            - Statlib.HighDim.Vocabulary.nuclearNorm A := by
        rw [hsym (A + D) H, hadd H D, hHA]
        ring
      rw [h3]
      linarith [h2]
    obtain ⟨H, hH1, hH2, hH3⟩ :=
      statopia_math_node_157761670_67255614 m n r A U Sigma V hArank hAfact hUorth hVorth
        hSigmaDiag hSigmaNonneg Delta
    refine ⟨H, hH1, hH2, hH3, htwo H hH1 hH2⟩
  /- @proof-region region.target-node.session.98ea5cf5d799b959 end -/

end Statlib.Imported
