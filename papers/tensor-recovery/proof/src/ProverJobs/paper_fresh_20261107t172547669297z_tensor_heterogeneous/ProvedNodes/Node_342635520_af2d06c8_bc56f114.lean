import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_342635520_af2d06c8 : ∀ {m n : ℕ} (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hc : 0 ≤ c),
    Statlib.HighDim.Vocabulary.nuclearNorm (c • A)
      = c * Statlib.HighDim.Vocabulary.nuclearNorm A := by
  /- @proof-region region.target-node.session.400039a0fffeb259 begin -/
  intro m n c A hc
  have hlin : ∀ X : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner (c • A) X
        = c * Statlib.HighDim.MatrixAnalysis.traceInner A X := by
    intro X
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rcases eq_or_lt_of_le hc with h0 | hpos
  · rw [h0.symm]
    simp only [zero_smul, zero_mul]
    exact (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg
      (0 : Matrix (Fin m) (Fin n) ℝ)).2.mpr rfl
  · have hchar : ∀ B : Matrix (Fin m) (Fin n) ℝ,
        Statlib.HighDim.Vocabulary.nuclearNorm B
          = ⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
              Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
            Statlib.HighDim.MatrixAnalysis.traceInner B X.1 := by
      intro B
      exact Statlib.HighDim.MatrixAnalysis.nuclearNorm_eq_iSup_opNorm_le_one B
    haveI : Nonempty {X : Matrix (Fin m) (Fin n) ℝ //
        Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1} :=
      ⟨⟨0, by
        rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
        simp⟩⟩
    have hbdd : BddAbove (Set.range fun X : {X : Matrix (Fin m) (Fin n) ℝ //
        Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1} =>
        Statlib.HighDim.MatrixAnalysis.traceInner A X.1) := by
      refine ⟨Statlib.HighDim.Vocabulary.nuclearNorm A, ?_⟩
      rintro b ⟨X, rfl⟩
      calc Statlib.HighDim.MatrixAnalysis.traceInner A X.1
          ≤ Statlib.HighDim.Vocabulary.nuclearNorm A *
              Statlib.HighDim.MatrixAnalysis.opNorm X.1 :=
            Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op A X.1
        _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm A * 1 :=
            mul_le_mul_of_nonneg_left X.2 (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg A).1
        _ = Statlib.HighDim.Vocabulary.nuclearNorm A := mul_one _
    have hub : (⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
          Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
        c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1)
        ≤ c * Statlib.HighDim.Vocabulary.nuclearNorm A := by
      rw [hchar A]
      exact ciSup_le
        (fun X => mul_le_mul_of_nonneg_left (le_ciSup hbdd X) (le_of_lt hpos))
    have hlb : c * Statlib.HighDim.Vocabulary.nuclearNorm A
        ≤ ⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
            Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
          c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1 := by
      have hbddc : BddAbove (Set.range fun X : {X : Matrix (Fin m) (Fin n) ℝ //
          Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1} =>
          c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1) := by
        obtain ⟨K, hK⟩ := hbdd
        exact ⟨c * K, fun y hy => by
          obtain ⟨X, rfl⟩ := hy
          exact mul_le_mul_of_nonneg_left (hK ⟨X, rfl⟩) (le_of_lt hpos)⟩
      rw [hchar A]
      have hstep : (⨆ Y : {X : Matrix (Fin m) (Fin n) ℝ //
            Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
          Statlib.HighDim.MatrixAnalysis.traceInner A Y.1)
          ≤ c⁻¹ * (⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
              Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
            c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1) := by
        refine ciSup_le (fun Y => ?_)
        have h1 : c * Statlib.HighDim.MatrixAnalysis.traceInner A Y.1
            ≤ ⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
                Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
              c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1 :=
          le_ciSup hbddc Y
        calc Statlib.HighDim.MatrixAnalysis.traceInner A Y.1
            = c⁻¹ * (c * Statlib.HighDim.MatrixAnalysis.traceInner A Y.1) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
          _ ≤ c⁻¹ * (⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
                Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
              c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      calc c * (⨆ Y : {X : Matrix (Fin m) (Fin n) ℝ //
            Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
            Statlib.HighDim.MatrixAnalysis.traceInner A Y.1)
          ≤ c * (c⁻¹ * (⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
              Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
              c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1)) :=
            mul_le_mul_of_nonneg_left hstep (le_of_lt hpos)
        _ = ⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
              Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
              c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1 := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
    calc Statlib.HighDim.Vocabulary.nuclearNorm (c • A)
        = ⨆ X : {X : Matrix (Fin m) (Fin n) ℝ //
            Statlib.HighDim.MatrixAnalysis.opNorm X ≤ 1},
            c * Statlib.HighDim.MatrixAnalysis.traceInner A X.1 := by
          rw [hchar (c • A)]
          exact iSup_congr (fun X => hlin X.1)
      _ = c * Statlib.HighDim.Vocabulary.nuclearNorm A := le_antisymm hub hlb
  /- @proof-region region.target-node.session.400039a0fffeb259 end -/

end Statlib.Imported
