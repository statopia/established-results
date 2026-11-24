import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_4112307054_afd53032 : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (kappa : ℝ) (hkappa : 0 ≤ kappa)
    (L : E →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (hL : ∀ v : E, Statlib.HighDim.MatrixAnalysis.opNorm (L v) ≤ kappa * ‖v‖)
    (x : Ω → E) (hx : Measurable x) (y : Ω → ℝ) (hy : Measurable y)
    (c : E) (psi : Ω → E) (hpsi : MemLp psi 2 P),
    Measurable (fun (ω : Ω) (r : Fin m) (col : Fin n) => L (y ω • x ω - c) r col) ∧
    Integrable (fun ω => (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2) P ∧
    (∫ ω, (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2 ∂P
        ≤ kappa ^ 2 * ∫ ω, ‖psi ω‖ ^ 2 ∂P) ∧
    (∀ r : Fin m,
      Measurable (fun (ω : Ω) (col : Fin n) => L (y ω • x ω - c) r col) ∧
      Integrable (fun ω => ∑ col : Fin n, (L (psi ω) r col) ^ 2) P ∧
      (∫ ω, (∑ col : Fin n, (L (psi ω) r col) ^ 2) ∂P
          ≤ kappa ^ 2 * ∫ ω, ‖psi ω‖ ^ 2 ∂P)) := by
  /- @proof-region region.target-node.session.01cf2b6e657257cb begin -/
  intro E _ _ _ _ Ω _ P _ m n hm hn kappa hkappa L hL x hx y hy c psi hpsi
  have hψ_asm : AEStronglyMeasurable psi P := hpsi.1
  have hpsi_sq : Integrable (fun ω => ‖psi ω‖ ^ 2) P :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hψ_asm).1 hpsi
  have hint_g : Integrable (fun ω => kappa ^ 2 * ‖psi ω‖ ^ 2) P :=
    hpsi_sq.const_mul (kappa ^ 2)
  have hcoord_le : ∀ (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) (i : Fin N), |z.ofLp i| ≤ ‖z‖ := by
    intro N z i
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin N => ℝ) z i
    simpa [Real.norm_eq_abs] using h
  have entry_le : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (col : Fin n),
      |A r col| ≤ Statlib.HighDim.MatrixAnalysis.opNorm A := by
    intro A r col
    have h1 : ‖(Matrix.toEuclideanLin A) (EuclideanSpace.single col (1 : ℝ))‖
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm A := by
      have h := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le A (EuclideanSpace.single col (1 : ℝ))
      rwa [EuclideanSpace.norm_single, norm_one, mul_one] at h
    have h2 : ((Matrix.toEuclideanLin A) (EuclideanSpace.single col (1 : ℝ))).ofLp r = A r col := by
      rw [Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, WithLp.ofLp_toLp,
        Matrix.mulVec_single_one]
      rfl
    have h3 := hcoord_le m ((Matrix.toEuclideanLin A) (EuclideanSpace.single col (1 : ℝ))) r
    rw [h2] at h3
    exact le_trans h3 h1
  have hrow_le : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m),
      (∑ col : Fin n, (A r col) ^ 2) ≤ (Statlib.HighDim.MatrixAnalysis.opNorm A) ^ 2 := by
    intro A r
    have h1 : ‖(Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))‖
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm A := by
      have h := Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le A (EuclideanSpace.single r (1 : ℝ))
      rwa [EuclideanSpace.norm_single, norm_one, mul_one] at h
    have hcoord : ∀ col : Fin n,
        ((Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))).ofLp col = A r col := by
      intro col
      rw [Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, WithLp.ofLp_toLp,
        Matrix.mulVec_single_one]
      rfl
    have hnorm := EuclideanSpace.norm_sq_eq
      ((Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ)))
    have hsum : (∑ col : Fin n, (A r col) ^ 2)
        = ‖(Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))‖ ^ 2 := by
      rw [hnorm]
      refine Finset.sum_congr rfl (fun col _ => ?_)
      rw [← hcoord col, Real.norm_eq_abs, pow_two, pow_two, abs_mul_abs_self]
    rw [hsum]
    have h2 := mul_le_mul h1 h1 (norm_nonneg _) (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A)
    calc ‖(Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))‖ ^ 2
        = ‖(Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))‖
          * ‖(Matrix.toEuclideanLin A.transpose) (EuclideanSpace.single r (1 : ℝ))‖ := by ring
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm A * Statlib.HighDim.MatrixAnalysis.opNorm A := h2
      _ = (Statlib.HighDim.MatrixAnalysis.opNorm A) ^ 2 := by ring
  have entry_clm : ∀ (r : Fin m) (col : Fin n), ∃ T : E →L[ℝ] ℝ, ∀ v : E, T v = L v r col := by
    intro r col
    let Tlin : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => L v r col
        map_add' := by
          intro u v
          simp [map_add]
        map_smul' := by
          intro a u
          simp [map_smul] }
    have hbdd : ∀ v : E, ‖Tlin v‖ ≤ kappa * ‖v‖ := by
      intro v
      have h1 : Tlin v = L v r col := rfl
      rw [h1, Real.norm_eq_abs]
      exact le_trans (entry_le (L v) r col) (hL v)
    exact ⟨Tlin.mkContinuous kappa hbdd, fun v => rfl⟩
  have hentry_meas : ∀ (r : Fin m) (col : Fin n),
      Measurable (fun ω : Ω => L (y ω • x ω - c) r col) := by
    intro r col
    obtain ⟨T, hT⟩ := entry_clm r col
    have h1 : Measurable (fun ω : Ω => L (x ω) r col) := by
      have hc : Measurable (fun ω : Ω => T (x ω)) := T.continuous.measurable.comp hx
      simpa [hT] using hc
    have h2 : Measurable (fun ω : Ω => y ω * (L (x ω) r col) - L c r col) :=
      (hy.mul h1).sub measurable_const
    have heq : (fun ω : Ω => L (y ω • x ω - c) r col)
        = fun ω => y ω * (L (x ω) r col) - L c r col := by
      funext ω
      simp [map_sub, map_smul, smul_eq_mul]
    rw [heq]
    exact h2
  have hmeas1 : Measurable (fun (ω : Ω) (r : Fin m) (col : Fin n) => L (y ω • x ω - c) r col) := by
    rw [measurable_pi_iff]
    intro r
    rw [measurable_pi_iff]
    exact hentry_meas r
  have hbound : ∀ ω : Ω, (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2
      ≤ kappa ^ 2 * ‖psi ω‖ ^ 2 := by
    intro ω
    have h1 : Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω)) ≤ kappa * ‖psi ω‖ := hL (psi ω)
    have h2 : (0 : ℝ) ≤ Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω)) :=
      Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (L (psi ω))
    have h3 : (0 : ℝ) ≤ kappa * ‖psi ω‖ := mul_nonneg hkappa (norm_nonneg _)
    have h4 : Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))
        * Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))
        ≤ (kappa * ‖psi ω‖) * (kappa * ‖psi ω‖) := mul_le_mul h1 h1 h2 h3
    calc (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2
        = Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))
          * Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω)) := by ring
      _ ≤ (kappa * ‖psi ω‖) * (kappa * ‖psi ω‖) := h4
      _ = kappa ^ 2 * ‖psi ω‖ ^ 2 := by ring
  have hLψ_asm : AEStronglyMeasurable (fun ω : Ω => L (psi ω)) P := by
    have hc := (L.mkContinuous kappa hL).continuous.comp_aestronglyMeasurable hψ_asm
    simpa using hc
  have hsq_asm : AEStronglyMeasurable
      (fun ω : Ω => (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2) P := by
    have hnorm : AEStronglyMeasurable (fun ω : Ω => ‖L (psi ω)‖) P :=
      continuous_norm.comp_aestronglyMeasurable hLψ_asm
    have hsq : AEStronglyMeasurable (fun ω : Ω => ‖L (psi ω)‖ ^ 2) P := hnorm.pow 2
    refine hsq.congr ?_
    filter_upwards with ω
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
  have hInt_op : Integrable
      (fun ω : Ω => (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2) P := by
    refine hint_g.mono' hsq_asm ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound ω
  have hInt_ineq : (∫ ω, (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2 ∂P)
      ≤ kappa ^ 2 * ∫ ω, ‖psi ω‖ ^ 2 ∂P := by
    have h := MeasureTheory.integral_mono hInt_op hint_g (fun ω => hbound ω)
    rwa [MeasureTheory.integral_const_mul] at h
  have hsum_asm : ∀ r : Fin m, AEStronglyMeasurable
      (fun ω : Ω => ∑ col : Fin n, (L (psi ω) r col) ^ 2) P := by
    intro r
    have hterm : ∀ col : Fin n, AEStronglyMeasurable (fun ω : Ω => (L (psi ω) r col) ^ 2) P := by
      intro col
      obtain ⟨T, hT⟩ := entry_clm r col
      have h1 : AEStronglyMeasurable (fun ω : Ω => L (psi ω) r col) P := by
        have hc := T.continuous.comp_aestronglyMeasurable hψ_asm
        simpa [hT] using hc
      exact h1.pow 2
    have hall : ∀ s : Finset (Fin n),
        AEStronglyMeasurable (fun ω : Ω => ∑ col ∈ s, (L (psi ω) r col) ^ 2) P := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ))).aestronglyMeasurable
      | insert a s ha ih =>
          have hstep : (fun ω : Ω => ∑ col ∈ insert a s, (L (psi ω) r col) ^ 2)
              = fun ω => (L (psi ω) r a) ^ 2 + ∑ col ∈ s, (L (psi ω) r col) ^ 2 := by
            funext ω
            rw [Finset.sum_insert ha]
          rw [hstep]
          simpa using (hterm a).add ih
    simpa using hall Finset.univ
  have hInt_row : ∀ r : Fin m,
      Integrable (fun ω : Ω => ∑ col : Fin n, (L (psi ω) r col) ^ 2) P := by
    intro r
    refine hint_g.mono' (hsum_asm r) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun col _ => sq_nonneg _))]
    calc (∑ col : Fin n, (L (psi ω) r col) ^ 2)
        ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2 := hrow_le (L (psi ω)) r
      _ ≤ kappa ^ 2 * ‖psi ω‖ ^ 2 := hbound ω
  have hmeas4 : ∀ r : Fin m, Measurable (fun (ω : Ω) (col : Fin n) => L (y ω • x ω - c) r col) := by
    intro r
    rw [measurable_pi_iff]
    exact hentry_meas r
  have hInt_row_ineq : ∀ r : Fin m,
      (∫ ω, (∑ col : Fin n, (L (psi ω) r col) ^ 2) ∂P)
        ≤ kappa ^ 2 * ∫ ω, ‖psi ω‖ ^ 2 ∂P := by
    intro r
    have h := MeasureTheory.integral_mono (hInt_row r) hint_g (fun ω => by
      calc (∑ col : Fin n, (L (psi ω) r col) ^ 2)
          ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (L (psi ω))) ^ 2 := hrow_le (L (psi ω)) r
        _ ≤ kappa ^ 2 * ‖psi ω‖ ^ 2 := hbound ω)
    rwa [MeasureTheory.integral_const_mul] at h
  exact ⟨hmeas1, hInt_op, hInt_ineq, fun r => ⟨hmeas4 r, hInt_row r, hInt_row_ineq r⟩⟩
  /- @proof-region region.target-node.session.01cf2b6e657257cb end -/

end Statlib.Imported

