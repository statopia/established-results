import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_3681997683_9ed13eb1_1610441b

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem independent_gaussian_scale_trace_2aa9e0e0 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 0 < r) (A G : Ω → Fin r → ℝ)
    (hA : AEMeasurable A P) (hIndep : IndepFun A G P)
    (hG : HasLaw G (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) P)
    (d : ℝ) (f : (Fin r → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hBound : ∃ M : ℝ, ∀ x : Fin r → ℝ,
      ‖fderiv ℝ f x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ M),
    (∫ ω : Ω, fderiv ℝ f (A ω + d • G ω) (G ω) ∂P) =
      d * (∫ ω : Ω, ∑ j : Fin r,
        iteratedFDeriv ℝ 2 f (A ω + d • G ω)
          (fun _ : Fin 2 => Pi.single j (1 : ℝ)) ∂P) := by
  /- @proof-region region.target-node.session.5bb5da920af5d5ef begin -/
  intro Ω _ P _ r hr A G hA hIndep hG d f hf hBound
  obtain ⟨M, hM⟩ := hBound
  let E := Fin r → ℝ
  let ν := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  let e : Fin r → E := fun j => Pi.single j 1
  let T : E → E → E := fun a x => a + d • x
  let φ : E → Fin r → E → ℝ := fun a j x => fderiv ℝ f (T a x) (e j)
  let H : E → Fin r → E → ℝ := fun a j x =>
    iteratedFDeriv ℝ 2 f (T a x) (fun _ => e j)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hC : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hφC (a : E) (j : Fin r) : ContDiff ℝ 1 (φ a j) := by
    have hT : ContDiff ℝ 1 (T a) := contDiff_const.add (contDiff_id.const_smul d)
    exact (hC.comp hT).clm_apply contDiff_const
  have hHess (y v w : E) :
      fderiv ℝ (fderiv ℝ f) y v w =
        iteratedFDeriv ℝ 2 f y (fun i => Fin.cases v (fun _ => w) i) := by
    rw [iteratedFDeriv_succ_apply_right (n := 1), iteratedFDeriv_one_apply]
    rfl
  have hφD (a : E) (j : Fin r) (x v : E) :
      fderiv ℝ (φ a j) x v = d * iteratedFDeriv ℝ 2 f (T a x)
        (fun i => Fin.cases v (fun _ => e j) i) := by
    let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    have hT : HasFDerivAt (T a) (d • L) x := (L.hasFDerivAt.const_smul d).const_add a
    have hD := ((hC.differentiable (by norm_num) (T a x)).hasFDerivAt.comp x hT).clm_apply
      (show HasFDerivAt (fun _ : E => e j) 0 x from hasFDerivAt_const _ _)
    change HasFDerivAt (φ a j) _ x at hD
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add]
    change (fderiv ℝ (fderiv ℝ f) (T a x) (d • v)) (e j) = _
    rw [map_smul]
    change d * fderiv ℝ (fderiv ℝ f) (T a x) v (e j) = _
    rw [hHess]
  have hφB (a : E) (j : Fin r) (x : E) : |φ a j x| ≤ M * ‖e j‖ := by
    exact ((fderiv ℝ f (T a x)).le_opNorm (e j)).trans
      (mul_le_mul_of_nonneg_right (hM _).1 (norm_nonneg _))
  have hφDB (a : E) (j : Fin r) (x : E) : ‖fderiv ℝ (φ a j) x‖ ≤ |d| * M * ‖e j‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖fderiv ℝ (φ a j) x v‖ ≤ _
    rw [hφD, norm_mul, Real.norm_eq_abs d]
    have h := (iteratedFDeriv ℝ 2 f (T a x)).le_opNorm
      (fun i => Fin.cases v (fun _ => e j) i)
    rw [Fin.prod_univ_two] at h
    change ‖iteratedFDeriv ℝ 2 f (T a x) (fun i => Fin.cases v (fun _ => e j) i)‖ ≤
      ‖iteratedFDeriv ℝ 2 f (T a x)‖ * (‖v‖ * ‖e j‖) at h
    calc
      _ ≤ |d| * (‖iteratedFDeriv ℝ 2 f (T a x)‖ * (‖v‖ * ‖e j‖)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ |d| * (M * (‖v‖ * ‖e j‖)) := by gcongr; exact (hM _).2
      _ = _ := by ring
  have hcoord (a : E) (j : Fin r) :
      (∫ x : E, x j * φ a j x ∂ν) = ∫ x : E, d * H a j x ∂ν := by
    have hb : ∃ C : ℝ, ∀ x, |φ a j x| ≤ C ∧ ‖fderiv ℝ (φ a j) x‖ ≤ C := by
      refine ⟨max (M * ‖e j‖) (|d| * M * ‖e j‖), fun x => ⟨?_, ?_⟩⟩
      · exact (hφB a j x).trans (le_max_left ..)
      · exact (hφDB a j x).trans (le_max_right ..)
    have hip := (statopia_math_node_3681997683_9ed13eb1 ν r id HasLaw.id
      (e j) (φ a j)).1 (hφC a j) hb
    have hd (x : E) : fderiv ℝ (φ a j) x (e j) = d * H a j x := by
      rw [hφD]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have he (x : E) : dotProduct x (e j) = x j := by
      simp only [e, dotProduct_single, mul_one]
    calc
      _ = ∫ x : E, dotProduct x (e j) * φ a j x ∂ν := by simp only [he]
      _ = ∫ x : E, fderiv ℝ (φ a j) x (e j) ∂ν := hip
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hd)
  let μ : Measure E := Measure.map A P
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hA
  letI : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    rw [← hG.map_eq]
    exact Measure.isProbabilityMeasure_map hG.aemeasurable
  have hjoint : HasLaw (fun ω => (A ω, G ω)) (μ.prod ν) P := by
    refine ⟨hA.prodMk hG.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA hG.aemeasurable).mp hIndep, hG.map_eq]
  have hνnorm : Integrable (fun x : E => ‖x‖) ν := by
    refine (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
      r 1 (by norm_num)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using
      (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans (Real.add_one_le_exp ‖x‖)
  let F : E × E → ℝ := fun z => fderiv ℝ f (T z.1 z.2) z.2
  let K : E × E → ℝ := fun z => ∑ j : Fin r, H z.1 j z.2
  have hTc : Continuous (fun z : E × E => T z.1 z.2) :=
    continuous_fst.add (continuous_snd.const_smul d)
  have hFc : Continuous F := (hC.continuous.comp hTc).clm_apply continuous_snd
  have hHc (j : Fin r) : Continuous (fun z : E × E => H z.1 j z.2) := by
    have hb := (hf.continuous_iteratedFDeriv (m := 2) (by norm_num)).comp hTc
    change Continuous (fun z : E × E => iteratedFDeriv ℝ 2 f (T z.1 z.2) (fun _ => e j))
    fun_prop
  have hHB (z : E × E) (j : Fin r) : ‖H z.1 j z.2‖ ≤ M * (‖e j‖ * ‖e j‖) := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 f (T z.1 z.2)‖ * (‖e j‖ * ‖e j‖) := by
        simpa only [H, Fin.prod_univ_two] using
          (iteratedFDeriv ℝ 2 f (T z.1 z.2)).le_opNorm (fun _ => e j)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM _).2 (by positivity)
  have hFi : Integrable F (μ.prod ν) := by
    refine ((hνnorm.const_mul M).comp_snd μ).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    exact ((fderiv ℝ f (T z.1 z.2)).le_opNorm z.2).trans
      (mul_le_mul_of_nonneg_right (hM _).1 (norm_nonneg _))
  have hHi (j : Fin r) : Integrable (fun z : E × E => H z.1 j z.2) (μ.prod ν) :=
    (integrable_const (M * (‖e j‖ * ‖e j‖))).mono' (hHc j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hHB z j)
  have hKi : Integrable K (μ.prod ν) :=
    integrable_finset_sum Finset.univ (fun j _ => hHi j)
  have h_basis (x : E) : (∑ j : Fin r, x j • e j) = x := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · change x i * (e i) i = x i
      simp [e, Pi.single]
    · intro j _ hj
      change x j * (e j) i = 0
      simp [e, Pi.single, Ne.symm hj]
    · simp
  have hFsum (a x : E) : F (a, x) = ∑ j : Fin r, x j * φ a j x := by
    let L := fderiv ℝ f (T a x)
    change L x = _
    rw [← congrArg (fun v : E => L v) (h_basis x), map_sum]
    congr 1
    funext j
    rw [map_smul]
    rfl
  have hinner (a : E) : (∫ x : E, F (a, x) ∂ν) = d * ∫ x : E, K (a, x) ∂ν := by
    have hi (j : Fin r) : Integrable (fun x : E => x j * φ a j x) ν := by
      have hm : Continuous (fun x : E => x j * φ a j x) := by
        have := (hφC a j).continuous
        fun_prop
      refine ((hνnorm.const_mul (M * ‖e j‖))).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (φ a j x), mul_comm (M * ‖e j‖)]
      exact mul_le_mul (norm_le_pi_norm x j) (hφB a j x) (abs_nonneg _) (norm_nonneg _)
    have hiH (j : Fin r) : Integrable (fun x : E => H a j x) ν := by
      have hc : Continuous (fun x : E => H a j x) := (hHc j).comp
        (show Continuous (fun x : E => (a, x)) by fun_prop)
      exact (integrable_const (M * (‖e j‖ * ‖e j‖))).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hHB (a, x) j)
    calc
      _ = ∫ x : E, ∑ j : Fin r, x j * φ a j x ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall (hFsum a))
      _ = ∑ j : Fin r, ∫ x : E, x j * φ a j x ∂ν :=
        integral_finset_sum Finset.univ (fun j _ => hi j)
      _ = ∑ j : Fin r, d * ∫ x : E, H a j x ∂ν := by
        apply Finset.sum_congr rfl
        intro j _
        exact (hcoord a j).trans (integral_const_mul d _)
      _ = _ := by
        rw [← Finset.mul_sum, integral_finset_sum Finset.univ (fun j _ => hiH j)]
  have hKc : Continuous K := by
    dsimp only [K]
    fun_prop
  have hFmap : (∫ ω, F (A ω, G ω) ∂P) = ∫ z, F z ∂μ.prod ν :=
    hjoint.integral_comp hFc.aestronglyMeasurable
  have hKmap : (∫ ω, K (A ω, G ω) ∂P) = ∫ z, K z ∂μ.prod ν :=
    hjoint.integral_comp hKc.aestronglyMeasurable
  change (∫ ω, F (A ω, G ω) ∂P) = d * ∫ ω, K (A ω, G ω) ∂P
  rw [hFmap, hKmap, integral_prod F hFi, integral_prod K hKi, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)
  /- @proof-region region.target-node.session.5bb5da920af5d5ef end -/

end Statlib.Imported

