import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

import Statlib.StatFoundation.Convergence.CentralLimitTheorem.LindebergFeller
import Mathlib.Probability.Distributions.Gaussian.Real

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
theorem statopia_math_node_1702702632_11601c46 : ∀ {Ω : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → ProbabilityMeasure (Ω n))
    (X : (n : ℕ) → Fin (n + 1) → Ω n → ℝ)
    (hMeas : ∀ (n : ℕ) (i : Fin (n + 1)), Measurable (X n i))
    (hIndep : ∀ n : ℕ, iIndepFun (X n) (P n).toMeasure)
    (hMean : ∀ (n : ℕ) (i : Fin (n + 1)),
      (∫ ω, X n i ω ∂((P n).toMeasure)) = 0)
    (hSecond : ∀ (n : ℕ) (i : Fin (n + 1)), MemLp (X n i) 2 (P n).toMeasure)
    (varianceLimit : ℝ) (hPos : 0 < varianceLimit)
    (hVar : Tendsto (fun n : ℕ => ∑ i : Fin (n + 1),
      ∫ ω, (X n i ω) ^ (2 : ℕ) ∂((P n).toMeasure)) atTop (𝓝 varianceLimit))
    (hLindeberg : ∀ eps : ℝ, 0 < eps →
      Tendsto (fun n : ℕ => ∑ i : Fin (n + 1),
        ∫ ω in {ω : Ω n | eps < |X n i ω|},
          (X n i ω) ^ (2 : ℕ) ∂((P n).toMeasure)) atTop (𝓝 0)),
    cltNormalLimit P (fun (n : ℕ) (ω : Ω n) => ∑ i : Fin (n + 1), X n i ω)
      (Real.toNNReal varianceLimit) := by
  /- @proof-region region.external.c7363fdde090e7f18aea0439509a0d9d begin -/
  intro Ω _ P X hMeas hIndep hMean hSecond varianceLimit hPos hVar hLindeberg
  let v : ℕ → ℝ := fun n => ∑ i : Fin (n + 1), ∫ ω, X n i ω ^ 2 ∂(P n).toMeasure
  have hv : Tendsto v atTop (𝓝 varianceLimit) := hVar
  have hb : ∀ᶠ n in atTop, varianceLimit / 2 < v n :=
    hv.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  let a : ℕ → ℝ := fun n => Real.sqrt (v (n + N))
  have ha : ∀ n, 0 < a n := by
    intro n
    apply Real.sqrt_pos.2
    have hn := hN (n + N) (by omega)
    linarith
  have haSq (n : ℕ) : a n ^ 2 = v (n + N) := by
    apply Real.sq_sqrt
    have hn := hN (n + N) (by omega)
    linarith
  have haLim : Tendsto a atTop (𝓝 (Real.sqrt varianceLimit)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_add_atTop_iff_nat N).2 hv)
  let μ : Measure (∀ n, Ω n) := Measure.infinitePi (fun n => (P n).toMeasure)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have he (n : ℕ) : MeasurePreserving (Function.eval n) μ (P n).toMeasure :=
    measurePreserving_eval_infinitePi (fun n => (P n).toMeasure) n
  let Y (n : ℕ) (i : Fin (n + N + 1)) (ω : ∀ j, Ω j) := X (n + N) i (ω (n + N))
  have hm (n : ℕ) (i : Fin (n + N + 1)) : Measurable (Y n i) :=
    (hMeas _ _).comp (he _).measurable
  have hmap (n : ℕ) {β : Type} [MeasurableSpace β]
      {f : Ω n → β} (hf : Measurable f) :
      Measure.map (f ∘ Function.eval n) μ = Measure.map f (P n).toMeasure := by
    rw [← Measure.map_map hf (he n).measurable, (he n).map_eq]
  have hi (n : ℕ) : iIndepFun (Y n) μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm n i).aemeasurable)]
    change Measure.map ((fun ω i => X (n + N) i ω) ∘ Function.eval (n + N)) μ = _
    rw [hmap _ (measurable_pi_lambda _ (hMeas (n + N))),
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hMeas (n + N) i).aemeasurable)).1 (hIndep _)]
    congr 1
    funext i
    exact (hmap _ (hMeas _ _)).symm
  have hInt (n : ℕ) {f : Ω n → ℝ} (hf : Measurable f) :
      (∫ ω, f (ω n) ∂μ) = ∫ ω, f ω ∂(P n).toMeasure := by
    rw [← integral_map (he n).measurable.aemeasurable hf.aestronglyMeasurable, (he n).map_eq]
  have hmu (n : ℕ) (i : Fin (n + N + 1)) : ∫ ω, Y n i ω ∂μ = 0 :=
    (hInt _ (hMeas _ _)).trans (hMean _ _)
  have h2 (n : ℕ) (i : Fin (n + N + 1)) : MemLp (Y n i) 2 μ :=
    (hSecond _ _).comp_measurePreserving (he _)
  have hvY (n : ℕ) : ∑ i, ∫ ω, Y n i ω ^ 2 ∂μ = a n ^ 2 := by
    rw [haSq]
    exact Finset.sum_congr rfl (fun i _ => hInt _ ((hMeas _ i).pow_const 2))
  have htail (n : ℕ) (i : Fin (n + N + 1)) (t : ℝ) :
      (∫ ω in {ω | t < |Y n i ω|}, Y n i ω ^ 2 ∂μ) =
        ∫ ω in {ω | t < |X (n + N) i ω|}, X (n + N) i ω ^ 2 ∂(P (n + N)).toMeasure := by
    let A : Set (Ω (n + N)) := {ω | t < |X (n + N) i ω|}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (hMeas _ i).abs
    have hB : MeasurableSet {ω | t < |Y n i ω|} :=
      measurableSet_lt measurable_const (hm n i).abs
    rw [← integral_indicator hA, ← integral_indicator hB]
    exact hInt (n + N) (((hMeas _ i).pow_const 2).indicator hA)
  have hL : ∀ ε > 0, Tendsto
      (fun n => Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (Y n) (a n) ε)
      atTop (𝓝 0) := by
    intro ε hε
    have hstar (n : ℕ) :
        Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (Y n) (a n) ε =
          (∑ i, ∫ ω in {ω | ε * a n < |Y n i ω|}, Y n i ω ^ 2 ∂μ) / a n ^ 2 := by
      unfold Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum
      ring
    let b := Real.sqrt (varianceLimit / 2)
    have hbpos : 0 < b := Real.sqrt_pos.2 (by linarith)
    have hba (n : ℕ) : b ≤ a n := by
      apply Real.sqrt_le_sqrt
      exact (hN (n + N) (by omega)).le
    let T : ℕ → ℝ := fun n => ∑ i : Fin (n + 1),
      ∫ ω in {ω | ε * b < |X n i ω|}, X n i ω ^ 2 ∂(P n).toMeasure
    have hT : Tendsto (fun n => T (n + N)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).2 (hLindeberg (ε * b) (mul_pos hε hbpos))
    have hA : Tendsto (fun n => a n ^ 2) atTop (𝓝 varianceLimit) := by
      simpa only [haSq] using (tendsto_add_atTop_iff_nat N).2 hv
    have hu : Tendsto (fun n => T (n + N) / a n ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hT.div hA (ne_of_gt hPos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      change 0 ≤ Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (Y n) (a n) ε
      rw [hstar n]
      exact div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)
    · intro n
      change Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (Y n) (a n) ε ≤ T (n + N) / a n ^ 2
      rw [hstar n]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [htail n i (ε * a n)]
      apply setIntegral_mono_set ((hSecond _ i).integrable_sq.integrableOn)
      · exact Eventually.of_forall fun ω => sq_nonneg _
      · exact Eventually.of_forall fun ω hω =>
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hba n) hε.le) hω
  let Z (n : ℕ) (ω : ∀ j, Ω j) : ℝ := (∑ i, Y n i ω) / a n
  have hZ (n : ℕ) : Measurable (Z n) :=
    (Finset.measurable_sum _ (fun i _ => hm n i)).div_const _
  let Q (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨Measure.map (Z n) μ, Measure.isProbabilityMeasure_map (hZ n).aemeasurable⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  obtain ⟨ν, hchar, hν⟩ :=
    Statlib.StatFoundation.Convergence.LindebergFeller.lindeberg_feller_central_limit_theorem
      (μ := μ) (k := fun n => n + N + 1) (fun n => Nat.succ_pos (n + N)) ha hm hi hmu h2 hvY hL
  have hνG : ν = G := ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext hchar))
  have hQ : Tendsto Q atTop (𝓝 G) := hνG ▸ hν
  let c := Real.sqrt varianceLimit
  have hc : Tendsto (fun n => diracProba (a n)) atTop (𝓝 (diracProba c)) :=
    continuous_diracProba.continuousAt.tendsto.comp haLim
  let F : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ → ProbabilityMeasure (ℝ × ℝ) :=
    fun p => p.1.prod p.2
  have hF : Continuous F := ProbabilityMeasure.continuous_prod
  have hp : Tendsto (fun n => (diracProba (a n)).prod (Q n)) atTop
      (𝓝 ((diracProba c).prod G)) := hF.continuousAt.tendsto.comp (hc.prodMk_nhds hQ)
  let mulFn : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  have hmFn : Continuous mulFn := continuous_fst.mul continuous_snd
  let R (n : ℕ) := ((diracProba (a n)).prod (Q n)).map hmFn.measurable.aemeasurable
  let R₀ := ((diracProba c).prod G).map hmFn.measurable.aemeasurable
  have hR : Tendsto R atTop (𝓝 R₀) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hmFn
  have hScale (d : ℝ) (M : ProbabilityMeasure ℝ) :
      (((diracProba d).prod M).map hmFn.measurable.aemeasurable).toMeasure =
        Measure.map (fun x => d * x) M.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map mulFn ((Measure.dirac d).prod M.toMeasure) = _
    have hd : Measurable (Prod.mk d : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod]
    exact Measure.map_map hmFn.measurable hd
  have hR₀ : R₀.toMeasure = gaussianReal 0 (Real.toNNReal varianceLimit) := by
    change (((diracProba c).prod G).map hmFn.measurable.aemeasurable).toMeasure = _
    rw [hScale]
    change Measure.map (fun x => c * x) (gaussianReal 0 1) = _
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt hPos.le).trans (Real.coe_toNNReal _ hPos.le).symm
  let S (n : ℕ) (ω : Ω n) : ℝ := ∑ i, X n i ω
  have hS (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ (fun i _ => hMeas n i)
  have hRrow (n : ℕ) : (R n).toMeasure = Measure.map (S (n + N)) (P (n + N)).toMeasure := by
    change (((diracProba (a n)).prod (Q n)).map hmFn.measurable.aemeasurable).toMeasure = _
    rw [hScale]
    change Measure.map (fun x => a n * x) (Measure.map (Z n) μ) = _
    have hmul : Measurable (fun x : ℝ => a n * x) := measurable_const.mul measurable_id
    rw [Measure.map_map hmul (hZ n)]
    have heq : (fun x : ℝ => a n * x) ∘ Z n = S (n + N) ∘ Function.eval (n + N) := by
      funext ω
      exact mul_div_cancel₀ _ (ha n).ne'
    rw [heq, hmap _ (hS _)]
  intro x
  apply (tendsto_add_atTop_iff_nat N).1
  have hvne : Real.toNNReal varianceLimit ≠ 0 := fun h => hPos.not_ge (Real.toNNReal_eq_zero.1 h)
  letI : NoAtoms (gaussianReal 0 (Real.toNNReal varianceLimit)) := noAtoms_gaussianReal hvne
  have hfront : R₀.toMeasure (frontier (Iic x)) = 0 := by
    rw [hR₀, frontier_Iic]
    exact NoAtoms.measure_singleton x
  have hdist := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hR hfront
  have hreal : Tendsto (fun n => (R n).toMeasure.real (Iic x)) atTop
      (𝓝 (R₀.toMeasure.real (Iic x))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top R₀.toMeasure (Iic x))).tendsto.comp hdist
  have hCDF (n : ℕ) : (R n).toMeasure.real (Iic x) =
      (P (n + N)).toMeasure.real {ω | S (n + N) ω ≤ x} := by
    unfold Measure.real
    rw [hRrow, Measure.map_apply (hS _) measurableSet_Iic]
    rfl
  simpa only [hCDF, hR₀, cltGaussianCDF] using hreal
  /- @proof-region region.external.c7363fdde090e7f18aea0439509a0d9d end -/

end

end Statlib.Imported

