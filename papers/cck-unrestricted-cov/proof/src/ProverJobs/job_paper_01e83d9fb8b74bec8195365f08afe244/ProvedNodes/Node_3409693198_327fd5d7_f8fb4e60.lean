import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem g2_kernel_nuclear_majorants_327fd5d7 : ∀ (r : ℕ) (hr : 0 < r) (u : g2Space r),
    let outer : g2Space r → g2Space r → Matrix (Fin r) (Fin r) ℝ :=
      fun x y => Matrix.vecMulVec (fun i => x i) (fun j => y j)
    let H2 : g2Space r → Matrix (Fin r) (Fin r) ℝ := fun g => outer g g - 1
    let H3 : g2Space r → Matrix (Fin r) (Fin r) ℝ :=
      fun g => g2Dot u g • H2 g - outer u g - outer g u
    let N := @Statlib.HighDim.Vocabulary.nuclearNorm r r
    Continuous (fun g => N (H2 g)) ∧
      Continuous (fun g => N (H3 g)) ∧
      (∀ g : g2Space r,
        (0 ≤ N (H2 g) ∧ N (H2 g) ≤ ‖g‖ ^ (2 : ℕ) + (r : ℝ)) ∧
        (0 ≤ N (H3 g) ∧
          N (H3 g) ≤ |g2Dot u g| * (‖g‖ ^ (2 : ℕ) + (r : ℝ)) + 2 * ‖u‖ * ‖g‖)) := by
  /- @proof-region region.target-node.session.1973b8ac85e247d9 begin -/
  classical
  intro r hr u outer H2 H3 N
  have hc : Continuous (fun g : g2Space r => fun i : Fin r => g i) :=
    continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) i)
  have hdot : Continuous (g2Dot u) := continuous_const.dotProduct hc
  have h2c : Continuous H2 := by
    change Continuous (fun g => outer g g - (1 : Matrix (Fin r) (Fin r) ℝ))
    exact (hc.matrix_vecMulVec hc).sub continuous_const
  have h3c : Continuous H3 := by
    change Continuous (fun g => g2Dot u g • H2 g - outer u g - outer g u)
    exact ((hdot.smul h2c).sub (continuous_const.matrix_vecMulVec hc)).sub
      (hc.matrix_vecMulVec continuous_const)
  let frob := @Statlib.HighDim.MatrixAnalysis.frobeniusNorm r r
  have hfrob (A : Matrix (Fin r) (Fin r) ℝ) :
      frob A = Real.sqrt (∑ i : Fin r, ∑ j : Fin r, (A i j)^2) := by
    rfl
  have hfrobNN (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ frob A := by
    rw [hfrob]
    exact Real.sqrt_nonneg _
  have hbound (A : Matrix (Fin r) (Fin r) ℝ) : N A ≤ Real.sqrt (r : ℝ) * frob A := by
    have hrank := Matrix.rank_le_card_width A
    rw [Fintype.card_fin] at hrank
    have hcast : (A.rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrank
    exact (Statlib.HighDim.MatrixAnalysis.nuclear_norm_le_sqrt_rank_mul_frobenius A).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcast) (hfrobNN A))
  have hnonneg (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ N A :=
    (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg A).1
  have hsub (A B : Matrix (Fin r) (Fin r) ℝ) : N (A - B) ≤ N A + N B := by
    have h := Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le A (-B)
    rw [Statlib.HighDim.MatrixRecovery.nuclearNorm_neg B] at h
    simpa only [sub_eq_add_neg, N] using h
  have hNc : Continuous N := by
    have hrow (i : Fin r) : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => A i) :=
      continuous_apply i
    have hsq (i : Fin r) : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ =>
        ∑ j : Fin r, (A i j)^2) := by
      simpa only [dotProduct, pow_two] using (hrow i).dotProduct (hrow i)
    have hsum : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ =>
        ∑ i : Fin r, ∑ j : Fin r, (A i j)^2) := by
      have hconst : Continuous (fun _ : Matrix (Fin r) (Fin r) ℝ => fun _ : Fin r => (1 : ℝ)) :=
        continuous_const
      simpa only [dotProduct, one_mul] using hconst.dotProduct (continuous_pi hsq)
    have hfc : Continuous frob := Real.continuous_sqrt.comp hsum
    rw [continuous_iff_continuousAt]
    intro B
    change Filter.Tendsto N (nhds B) (nhds (N B))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hf : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => Real.sqrt (r : ℝ) * frob (A - B)) :=
      continuous_const.mul (hfc.comp (continuous_id.sub continuous_const))
    have hzero : frob (B - B) = 0 := by rw [sub_self, hfrob]; simp
    have ht := hf.continuousAt (x := B)
    change Filter.Tendsto _ (nhds B) (nhds (Real.sqrt (r : ℝ) * frob (B - B))) at ht
    rw [hzero, mul_zero] at ht
    apply Filter.Tendsto.squeeze continuousAt_const ht
    · intro A
      exact dist_nonneg
    · intro A
      change dist (N A) (N B) ≤ Real.sqrt (r : ℝ) * frob (A - B)
      rw [Real.dist_eq, abs_le]
      have hab : A - B + B = A := sub_add_cancel A B
      have hba : B - A + A = B := sub_add_cancel B A
      have h₁ : N A ≤ N (A - B) + N B := by
        have h := Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le (A - B) B
        rw [hab] at h
        exact h
      have h₂ : N B ≤ N (A - B) + N A := by
        have h := Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le (B - A) A
        rw [hba, ← neg_sub A B, Statlib.HighDim.MatrixRecovery.nuclearNorm_neg] at h
        exact h
      have h₃ := hbound (A - B)
      constructor <;> linarith only [h₁, h₂, h₃]
  have houter (x y : g2Space r) : N (outer x y) ≤ ‖x‖ * ‖y‖ := by
    have hrank : (outer x y).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hcast : ((outer x y).rank : ℝ) ≤ 1 := by exact_mod_cast hrank
    calc
      N (outer x y) ≤ Real.sqrt ((outer x y).rank : ℝ) * frob (outer x y) :=
        Statlib.HighDim.MatrixAnalysis.nuclear_norm_le_sqrt_rank_mul_frobenius (outer x y)
      _ ≤ 1 * frob (outer x y) :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hcast)
          (hfrobNN _)
      _ = ‖x‖ * ‖y‖ := by
        have hx : ‖x‖ ^ 2 = ∑ i : Fin r, (x i)^2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
        have hy : ‖y‖ ^ 2 = ∑ j : Fin r, (y j)^2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
        rw [one_mul, hfrob]
        have hxy : (∑ i : Fin r, ∑ j : Fin r, (outer x y i j)^2) = (‖x‖ * ‖y‖)^2 := by
          rw [mul_pow, hx, hy, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          change (x i * y j)^2 = _
          rw [mul_pow]
        rw [hxy, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hone : N (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (r : ℝ) := by
    have hf : frob (1 : Matrix (Fin r) (Fin r) ℝ) = Real.sqrt (r : ℝ) := by
      rw [hfrob]
      congr 1
      change Statlib.HighDim.Vocabulary.frobeniusNormSq (1 : Matrix (Fin r) (Fin r) ℝ) = _
      rw [Statlib.HighDim.MatrixAnalysis.frobSq_eq_trace]
      simp
    calc
      N (1 : Matrix (Fin r) (Fin r) ℝ) ≤ Real.sqrt (r : ℝ) * frob 1 := hbound 1
      _ = (r : ℝ) := by rw [hf, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hsmul_pos (a : ℝ) (ha : 0 ≤ a) (A : Matrix (Fin r) (Fin r) ℝ) :
      N (a • A) ≤ a * N A := by
    let op := @Statlib.HighDim.MatrixAnalysis.opNorm r r
    let ip := @Statlib.HighDim.MatrixAnalysis.traceInner r r
    letI : Nonempty {X : Matrix (Fin r) (Fin r) ℝ // op X ≤ 1} := by
      refine ⟨⟨0, ?_⟩⟩
      change Statlib.HighDim.MatrixAnalysis.opNorm (0 : Matrix (Fin r) (Fin r) ℝ) ≤ 1
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, norm_zero]
      exact zero_le_one
    change Statlib.HighDim.Vocabulary.nuclearNorm (a • A) ≤ a * N A
    rw [Statlib.HighDim.MatrixAnalysis.nuclearNorm_eq_iSup_opNorm_le_one]
    apply ciSup_le
    intro X
    have hX : op X.val ≤ 1 := X.property
    have hle : ip A X.val ≤ N A := calc
      ip A X.val ≤ N A * op X.val := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op A X.val
      _ ≤ N A * 1 := mul_le_mul_of_nonneg_left hX (hnonneg A)
      _ = N A := mul_one _
    have heq : ip (a • A) X.val = a * ip A X.val := by
      unfold ip Statlib.HighDim.MatrixAnalysis.traceInner
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
      rfl
    change ip (a • A) X.val ≤ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle ha
  have hsmul (a : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) : N (a • A) ≤ |a| * N A := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
      exact hsmul_pos a ha A
    · rw [abs_of_nonpos ha]
      have h := hsmul_pos (-a) (neg_nonneg.mpr ha) A
      rw [neg_smul] at h
      change Statlib.HighDim.Vocabulary.nuclearNorm (-(a • A)) ≤ -a * N A at h
      rwa [Statlib.HighDim.MatrixRecovery.nuclearNorm_neg] at h
  refine ⟨hNc.comp h2c, hNc.comp h3c, ?_⟩
  intro g
  have h₂ : N (H2 g) ≤ ‖g‖ ^ (2 : ℕ) + (r : ℝ) := calc
    N (H2 g) ≤ N (outer g g) + N 1 := hsub (outer g g) 1
    _ ≤ ‖g‖ ^ (2 : ℕ) + (r : ℝ) := by
      rw [pow_two]
      exact add_le_add (houter g g) hone
  refine ⟨⟨hnonneg (H2 g), h₂⟩, hnonneg (H3 g), ?_⟩
  let a := g2Dot u g
  change N (a • H2 g - outer u g - outer g u) ≤ |a| * (‖g‖ ^ 2 + (r : ℝ)) + 2 * ‖u‖ * ‖g‖
  have ha : N (a • H2 g) ≤ |a| * (‖g‖ ^ (2 : ℕ) + (r : ℝ)) :=
    (hsmul a (H2 g)).trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg a))
  have hs₁ := hsub (a • H2 g) (outer u g)
  have hs₂ := hsub (a • H2 g - outer u g) (outer g u)
  calc
    _ ≤ (N (a • H2 g) + N (outer u g)) + N (outer g u) :=
      hs₂.trans (add_le_add hs₁ (le_refl (N (outer g u))))
    _ ≤ (|a| * (‖g‖ ^ (2 : ℕ) + (r : ℝ)) + ‖u‖ * ‖g‖) + ‖g‖ * ‖u‖ :=
      add_le_add (add_le_add ha (houter u g)) (houter g u)
    _ = _ := by rw [mul_comm ‖g‖ ‖u‖, add_assoc, ← two_mul, mul_assoc]
  /- @proof-region region.target-node.session.1973b8ac85e247d9 end -/

end Statlib.Imported

