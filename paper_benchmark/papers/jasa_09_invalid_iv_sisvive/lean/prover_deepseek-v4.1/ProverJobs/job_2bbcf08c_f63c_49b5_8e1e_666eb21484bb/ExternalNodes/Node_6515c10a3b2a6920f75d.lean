import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open scoped BigOperators in (∀ (n p k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk1p : k1 ≤ p) (hk2p : k2 ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ)
    (thetaA : ℝ) (hthetaA_nonneg : 0 ≤ thetaA)
    (hthetaA_ub : ∀ v w : Fin p → ℝ,
      Statlib.Imported.supportCard v ≤ k1 → Statlib.Imported.supportCard w ≤ k2 →
      (∀ j : Fin p, v j * w j = 0) →
      |∑ i : Fin n, A.mulVec v i * A.mulVec w i| ≤
        thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w))
    (hthetaA_least : ∀ c : ℝ, 0 ≤ c →
      (∀ v w : Fin p → ℝ,
        Statlib.Imported.supportCard v ≤ k1 → Statlib.Imported.supportCard w ≤ k2 →
        (∀ j : Fin p, v j * w j = 0) →
        |∑ i : Fin n, A.mulVec v i * A.mulVec w i| ≤
          c * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
            Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w)) →
      thetaA ≤ c)
    (lamA : ℝ) (hlamA : 0 ≤ lamA)
    (alpha beta : Fin p → ℝ) (hdisj : ∀ j : Fin p, alpha j * beta j = 0)
    (halpha : Statlib.Imported.supportCard alpha ≤ k1)
    (hbeta_l1 : Statlib.HighDim.Vocabulary.l1Norm beta ≤ lamA * (k2 : ℝ))
    (hbeta_linf : ∀ j : Fin p, |beta j| ≤ lamA),
    |∑ i : Fin n, A.mulVec alpha i * A.mulVec beta i| ≤
      thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq alpha) *
        (lamA * Real.sqrt (k2 : ℝ))
    ∧
    (∀ (mm nn q r1 r2 : ℕ),
      1 ≤ r1 → 1 ≤ r2 →
      r1 ≤ min mm nn →
      r2 ≤ min mm nn →
      ∀ (Mcal : Matrix (Fin mm) (Fin nn) ℝ →ₗ[ℝ] (Fin q → ℝ)) (thetaM : ℝ),
        0 ≤ thetaM →
        (∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
          X1.rank ≤ r1 → X2.rank ≤ r2 →
          X1.transpose * X2 = 0 → X1 * X2.transpose = 0 →
          |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
            thetaM * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X1 *
              Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2) →
        (∀ c : ℝ, 0 ≤ c →
          (∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
            X1.rank ≤ r1 → X2.rank ≤ r2 →
            X1.transpose * X2 = 0 → X1 * X2.transpose = 0 →
            |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
              c * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X1 *
                Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2) →
          thetaM ≤ c) →
        ∀ (lamM : ℝ), 0 ≤ lamM →
          ∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
            X1.transpose * X2 = 0 → X1 * X2.transpose = 0 → X1.rank ≤ r1 →
            Statlib.HighDim.Vocabulary.nuclearNorm X2 ≤ lamM * (r2 : ℝ) →
            Statlib.HighDim.MatrixAnalysis.opNorm X2 ≤ lamM →
            |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
              thetaM * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2 *
                (lamM * Real.sqrt (r2 : ℝ)))))
axiom ext_cai_t_t_and_zhang_a_2013_compressed_sensing_and_6515c10a : (open scoped BigOperators in (∀ (n p k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk1p : k1 ≤ p) (hk2p : k2 ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ)
    (thetaA : ℝ) (hthetaA_nonneg : 0 ≤ thetaA)
    (hthetaA_ub : ∀ v w : Fin p → ℝ,
      Statlib.Imported.supportCard v ≤ k1 → Statlib.Imported.supportCard w ≤ k2 →
      (∀ j : Fin p, v j * w j = 0) →
      |∑ i : Fin n, A.mulVec v i * A.mulVec w i| ≤
        thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w))
    (hthetaA_least : ∀ c : ℝ, 0 ≤ c →
      (∀ v w : Fin p → ℝ,
        Statlib.Imported.supportCard v ≤ k1 → Statlib.Imported.supportCard w ≤ k2 →
        (∀ j : Fin p, v j * w j = 0) →
        |∑ i : Fin n, A.mulVec v i * A.mulVec w i| ≤
          c * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
            Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w)) →
      thetaA ≤ c)
    (lamA : ℝ) (hlamA : 0 ≤ lamA)
    (alpha beta : Fin p → ℝ) (hdisj : ∀ j : Fin p, alpha j * beta j = 0)
    (halpha : Statlib.Imported.supportCard alpha ≤ k1)
    (hbeta_l1 : Statlib.HighDim.Vocabulary.l1Norm beta ≤ lamA * (k2 : ℝ))
    (hbeta_linf : ∀ j : Fin p, |beta j| ≤ lamA),
    |∑ i : Fin n, A.mulVec alpha i * A.mulVec beta i| ≤
      thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq alpha) *
        (lamA * Real.sqrt (k2 : ℝ))
    ∧
    (∀ (mm nn q r1 r2 : ℕ),
      1 ≤ r1 → 1 ≤ r2 →
      r1 ≤ min mm nn →
      r2 ≤ min mm nn →
      ∀ (Mcal : Matrix (Fin mm) (Fin nn) ℝ →ₗ[ℝ] (Fin q → ℝ)) (thetaM : ℝ),
        0 ≤ thetaM →
        (∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
          X1.rank ≤ r1 → X2.rank ≤ r2 →
          X1.transpose * X2 = 0 → X1 * X2.transpose = 0 →
          |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
            thetaM * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X1 *
              Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2) →
        (∀ c : ℝ, 0 ≤ c →
          (∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
            X1.rank ≤ r1 → X2.rank ≤ r2 →
            X1.transpose * X2 = 0 → X1 * X2.transpose = 0 →
            |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
              c * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X1 *
                Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2) →
          thetaM ≤ c) →
        ∀ (lamM : ℝ), 0 ≤ lamM →
          ∀ X1 X2 : Matrix (Fin mm) (Fin nn) ℝ,
            X1.transpose * X2 = 0 → X1 * X2.transpose = 0 → X1.rank ≤ r1 →
            Statlib.HighDim.Vocabulary.nuclearNorm X2 ≤ lamM * (r2 : ℝ) →
            Statlib.HighDim.MatrixAnalysis.opNorm X2 ≤ lamM →
            |∑ i : Fin q, Mcal X1 i * Mcal X2 i| ≤
              thetaM * Statlib.HighDim.MatrixAnalysis.frobeniusNorm X2 *
                (lamM * Real.sqrt (r2 : ℝ)))))

