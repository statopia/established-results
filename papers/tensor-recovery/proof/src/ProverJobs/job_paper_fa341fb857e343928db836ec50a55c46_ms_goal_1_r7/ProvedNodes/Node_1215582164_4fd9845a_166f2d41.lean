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
theorem statopia_math_node_1215582164_4fd9845a : ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hM : Measurable M),
    Measurable (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm (M ω)) := by
  /- @proof-region region.target-node.session.7f56bb12f40ccccf begin -/
  intro m n Ω _ M hM
  have hentry : ∀ (i : Fin m) (j : Fin n), Measurable fun ω => M ω i j := by
    intro i j
    have h1 : Measurable fun ω => M ω i := (measurable_pi_iff.mp hM) i
    exact (measurable_pi_iff.mp h1) j
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin m),
      Measurable fun ω => ((Matrix.toEuclideanLin (M ω)) v).ofLp i := by
    intro v i
    have hgoal : (fun ω => ((Matrix.toEuclideanLin (M ω)) v).ofLp i)
        = fun ω => ∑ j : Fin n, M ω i j * v.ofLp j := by
      funext ω
      rw [Matrix.piLp_ofLp_toEuclideanLin, Matrix.toLin'_apply]
      rfl
    rw [hgoal]
    exact Finset.measurable_sum Finset.univ (fun j _ => (hentry i j).mul_const (v.ofLp j))
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n),
      Measurable fun ω => ‖(Matrix.toEuclideanLin (M ω)) v‖ := by
    intro v
    have hsum : Measurable fun ω => ∑ i : Fin m,
        ((Matrix.toEuclideanLin (M ω)) v).ofLp i * ((Matrix.toEuclideanLin (M ω)) v).ofLp i :=
      Finset.measurable_sum Finset.univ (fun i _ => (hcoord v i).mul (hcoord v i))
    have hsq : (fun ω => ‖(Matrix.toEuclideanLin (M ω)) v‖)
        = fun ω => Real.sqrt (∑ i : Fin m,
            ((Matrix.toEuclideanLin (M ω)) v).ofLp i * ((Matrix.toEuclideanLin (M ω)) v).ofLp i) := by
      funext ω
      rw [EuclideanSpace.norm_eq]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs, pow_two])
    rw [hsq]
    exact Real.continuous_sqrt.measurable.comp hsum
  set D : ℕ → EuclideanSpace ℝ (Fin n) := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n)) with hD
  have hDdense : Dense (Set.range D) := by
    rw [hD]
    exact TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin n))
  refine measurable_of_Iic (fun t => ?_)
  show MeasurableSet {ω : Ω | Statlib.HighDim.MatrixAnalysis.opNorm (M ω) ≤ t}
  by_cases ht : 0 ≤ t
  · have hset : {ω : Ω | Statlib.HighDim.MatrixAnalysis.opNorm (M ω) ≤ t}
        = ⋂ k : ℕ, {ω : Ω | ‖(Matrix.toEuclideanLin (M ω)) (D k)‖ ≤ t * ‖D k‖} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h k
        exact le_trans (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (M ω) (D k))
          (mul_le_mul_of_nonneg_right h (norm_nonneg (D k)))
      · intro h
        set fA : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
          LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M ω)) with hfA
        have hS : IsClosed {x : EuclideanSpace ℝ (Fin n) | ‖fA x‖ ≤ t * ‖x‖} :=
          isClosed_le fA.continuous.norm (continuous_const.mul continuous_norm)
        have hsub : Set.range D ⊆ {x : EuclideanSpace ℝ (Fin n) | ‖fA x‖ ≤ t * ‖x‖} := by
          rintro x ⟨k, rfl⟩
          exact h k
        have hall : ∀ x : EuclideanSpace ℝ (Fin n), ‖fA x‖ ≤ t * ‖x‖ := by
          intro x
          exact (hS.closure_subset_iff.mpr hsub) (by
            rw [Dense.closure_eq hDdense]
            exact Set.mem_univ x)
        have hop : Statlib.HighDim.MatrixAnalysis.opNorm (M ω) = ‖fA‖ := by
          rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def, hfA]
          rfl
        rw [hop]
        exact (ContinuousLinearMap.opNorm_le_iff ht).mpr hall
    rw [hset]
    exact MeasurableSet.iInter (fun k => measurableSet_Iic.preimage (hnorm (D k)))
  · have hempty : {ω : Ω | Statlib.HighDim.MatrixAnalysis.opNorm (M ω) ≤ t} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
      exact ⟨fun h => absurd h (not_le.mpr (lt_of_lt_of_le (not_le.mp ht)
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (M ω)))), fun h => h.elim⟩
    rw [hempty]
    exact MeasurableSet.empty
  /- @proof-region region.target-node.session.7f56bb12f40ccccf end -/

end Statlib.Imported

