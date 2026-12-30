import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem centered_product_weighted_moments_24de7e9f : ∀ (n : ℕ) (B : ℝ) (hB : 0 < B)
    (M : Fin n → ProbabilityMeasure ℝ)
    (hM : ∀ i : Fin n, (M i).toMeasure (Icc (-B) B) = 1)
    (a : Fin n → ℝ),
    let nu : Measure (Fin n → ℝ) := Measure.pi (fun i : Fin n => (M i).toMeasure)
    let mu : Fin n → ℝ := fun i => ∫ y : ℝ, y ∂((M i).toMeasure)
    let F : (Fin n → ℝ) → ℝ := fun z => ∑ i : Fin n, a i * (z i - mu i)
    (∀ᵐ z ∂nu, ∀ i : Fin n, z i ∈ Icc (-B) B) ∧
      (∫ z, F z ∂nu) = 0 ∧
      (∫ z, (F z) ^ (2 : ℕ) ∂nu) =
        ∑ i : Fin n, (a i) ^ (2 : ℕ) *
          ProbabilityTheory.variance (id : ℝ → ℝ) (M i).toMeasure := by
  /- @proof-region region.target-node.session.deba1d62760b643d begin -/
  classical
  intro n B hB M hM a
  dsimp only
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun i : Fin n => (M i).toMeasure)
  let μ : Fin n → ℝ := fun i => ∫ y : ℝ, y ∂((M i).toMeasure)
  let T : Fin n → (Fin n → ℝ) → ℝ := fun i z => a i * (z i - μ i)
  let F : (Fin n → ℝ) → ℝ := fun z => ∑ i, T i z
  change (∀ᵐ z ∂ν, ∀ i : Fin n, z i ∈ Icc (-B) B) ∧
    (∫ z, F z ∂ν) = 0 ∧ (∫ z, F z ^ 2 ∂ν) =
      ∑ i, a i ^ 2 * ProbabilityTheory.variance (id : ℝ → ℝ) (M i).toMeasure
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hEval (i : Fin n) : Measure.map (fun z : Fin n → ℝ => z i) ν = (M i).toMeasure := by
    change Measure.map (Function.eval i) (Measure.pi fun j : Fin n => (M j).toMeasure) = _
    rw [Measure.pi_map_eval]
    simp
  have hLaw (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ z, g (z i) ∂ν) = ∫ y, g y ∂((M i).toMeasure) := by
    rw [← hEval i]
    exact (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
  have hMarg (i : Fin n) : ∀ᵐ y ∂((M i).toMeasure), y ∈ Icc (-B) B := by
    apply (ae_mem_iff_measure_eq measurableSet_Icc.nullMeasurableSet).2
    simpa using hM i
  have hSupp : ∀ᵐ z ∂ν, ∀ i : Fin n, z i ∈ Icc (-B) B := by
    rw [ae_all_iff]
    intro i
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).1 (by
      rw [hEval i]
      exact hMarg i)
  have hId (i : Fin n) : Integrable (fun y : ℝ => y) (M i).toMeasure := by
    have h : MemLp (fun y : ℝ => y) 2 (M i).toMeasure := by
      apply MemLp.of_bound measurable_id.aestronglyMeasurable B
      filter_upwards [hMarg i] with y hy
      exact (Real.norm_eq_abs y).trans_le (abs_le.mpr hy)
    exact h.integrable (by norm_num)
  have hAffine (i : Fin n) : Measurable (fun y : ℝ => a i * (y - μ i)) := by
    fun_prop
  have hMeas (i : Fin n) : Measurable (T i) := (hAffine i).comp (measurable_pi_apply i)
  have hLp (i : Fin n) : MemLp (T i) 2 ν := by
    apply MemLp.of_bound (hMeas i).aestronglyMeasurable (|a i| * (B + |μ i|))
    filter_upwards [hSupp] with z hz
    rw [Real.norm_eq_abs]
    change |a i * (z i - μ i)| ≤ _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [(hz i).1, le_abs_self (μ i)]
    · linarith [(hz i).2, neg_abs_le (μ i)]
  have hZero (i : Fin n) : (∫ z, T i z ∂ν) = 0 := by
    change (∫ z, a i * (z i - μ i) ∂ν) = 0
    rw [hLaw i _ (hAffine i), integral_const_mul, integral_sub (hId i) (integrable_const _)]
    simp [μ, integral_const]
  have hMean : (∫ z, F z ∂ν) = 0 := by
    dsimp only [F]
    rw [integral_finset_sum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp [hZero]
  have hInd : iIndepFun T ν := by
    exact iIndepFun_pi (fun i => (hAffine i).aemeasurable)
  have hSum : (∑ i, T i) = F := by
    funext z
    exact Finset.sum_apply z Finset.univ T
  have hVar := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hLp i)
    (fun i _ j _ hij => hInd.indepFun hij)
  rw [hSum] at hVar
  have hFM : AEMeasurable F ν := by
    dsimp only [F]
    fun_prop
  have hSingle (i : Fin n) : ProbabilityTheory.variance (T i) ν =
      a i ^ 2 * ProbabilityTheory.variance (id : ℝ → ℝ) (M i).toMeasure := by
    rw [variance_eq_integral (hMeas i).aemeasurable, hZero i,
      variance_eq_integral measurable_id.aemeasurable]
    simp only [sub_zero, id_eq]
    change (∫ z, (a i * (z i - μ i)) ^ 2 ∂ν) =
      a i ^ 2 * ∫ y, (y - μ i) ^ 2 ∂((M i).toMeasure)
    rw [hLaw i _ ((hAffine i).pow_const 2)]
    simp only [mul_pow, integral_const_mul]
  refine ⟨hSupp, hMean, ?_⟩
  rw [variance_eq_integral hFM, hMean] at hVar
  simpa only [sub_zero, hSingle] using hVar
  /- @proof-region region.target-node.session.deba1d62760b643d end -/

end

end Statlib.Imported

