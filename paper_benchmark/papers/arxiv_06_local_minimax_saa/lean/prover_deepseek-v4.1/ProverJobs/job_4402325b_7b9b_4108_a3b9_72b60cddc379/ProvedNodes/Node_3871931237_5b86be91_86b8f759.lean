import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem cond_exp_minimizes_quadratic_risk_5b86be91 : ∀ (d : ℕ)
    (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_prob :
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma))
    (pi : Measure (Vec d))
    (hpi_prob : IsProbabilityMeasure pi)
    (hpi_sq : Integrable (fun t : Vec d => (eucNorm t) ^ 2) pi)
    (M : Vec d × Vec d → Vec d)
    (hM : ∀ᵐ p ∂(jointMeasure Sigma pi),
      M p = condExp (posteriorSigma d) (jointMeasure Sigma pi)
        (fun q : Vec d × Vec d => q.1) p),
    Integrable (fun p : Vec d × Vec d => (eucNorm (M p)) ^ 2)
        (jointMeasure Sigma pi) ∧
      Integrable
        (fun p : Vec d × Vec d =>
          eucDot (p.1 - M p) (H.mulVec (p.1 - M p)))
        (jointMeasure Sigma pi) ∧
      0 ≤ posteriorRisk Sigma H pi ∧
      ∀ g : Vec d × Vec d → Vec d,
        @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
          (inferInstance : MeasurableSpace (Vec d)) g →
        (∃ R : ℝ, 0 ≤ R ∧ ∀ p : Vec d × Vec d, eucNorm (g p) ≤ R) →
          Integrable
            (fun p : Vec d × Vec d =>
              eucDot (p.1 - g p) (H.mulVec (p.1 - g p)))
            (jointMeasure Sigma pi) ∧
          posteriorRisk Sigma H pi ≤
            ∫ p : Vec d × Vec d,
              eucDot (p.1 - g p) (H.mulVec (p.1 - g p))
              ∂(jointMeasure Sigma pi) := by
  /- @proof-region region.target-node.session.c24be4322bbebc33 begin -/
  intro d H Sigma hH_symm hH_psd hSigma_prob pi hpi_prob hpi_sq M hM
  have hnorm_sq_eq : ∀ v : Vec d,
      (eucNorm v) ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
    intro v
    unfold eucNorm eucDot
    rw [Real.sq_sqrt]
    · simp [sq]
    · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have hcoord_sq_le : ∀ (v : Vec d) (i : Fin d),
      (v i) ^ 2 ≤ (eucNorm v) ^ 2 := by
    intro v i
    rw [hnorm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin d => (v j) ^ 2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  haveI : IsProbabilityMeasure pi := hpi_prob
  haveI : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma) := hSigma_prob
  have hpi_coord_sq : ∀ i : Fin d,
      Integrable (fun t : Vec d => (t i) ^ 2) pi := by
    intro i
    refine hpi_sq.mono' ?_ ?_
    · exact ((continuous_apply i).pow 2).aestronglyMeasurable
    · filter_upwards with t
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (t i))] using hcoord_sq_le t i
  have hpi_coord : ∀ i : Fin d,
      Integrable (fun t : Vec d => t i) pi := by
    intro i
    have hb : Integrable (fun t : Vec d => (1 : ℝ) + (t i) ^ 2) pi :=
      (integrable_const (1 : ℝ)).add (hpi_coord_sq i)
    refine hb.mono' ?_ ?_
    · exact (continuous_apply i).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (t i + (1 / 2 : ℝ))]
      · nlinarith [sq_nonneg (t i - (1 / 2 : ℝ))]
  let μjoint := jointMeasure Sigma pi
  have hjoint_coord_sq : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => (p.1 i) ^ 2) μjoint := by
    intro i
    simpa [μjoint, jointMeasure] using
      (hpi_coord_sq i).comp_fst
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
  have hjoint_coord : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => p.1 i) μjoint := by
    intro i
    simpa [μjoint, jointMeasure] using
      (hpi_coord i).comp_fst
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
  have hm_le : posteriorSigma d ≤
      (inferInstance : MeasurableSpace (Vec d × Vec d)) := by
    have hcont_add : Continuous (fun p : Vec d × Vec d => p.1 + p.2) :=
      continuous_fst.add continuous_snd
    simpa [posteriorSigma] using hcont_add.measurable.comap_le
  haveI : IsProbabilityMeasure μjoint := by
    dsimp [μjoint, jointMeasure]
    infer_instance
  have hjoint_coord_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => p.1 i) 2 μjoint := by
    intro i
    exact (memLp_two_iff_integrable_sq
      (((continuous_apply i).comp continuous_fst).aestronglyMeasurable)).2
      (hjoint_coord_sq i)
  let ci : Fin d → Vec d × Vec d → ℝ := fun i =>
    condExp (posteriorSigma d) μjoint (fun p : Vec d × Vec d => p.1 i)
  have hci_memLp : ∀ i : Fin d, MemLp (ci i) 2 μjoint := by
    intro i
    exact MemLp.condExp (m := posteriorSigma d) (μ := μjoint)
      (f := fun p : Vec d × Vec d => p.1 i) (hjoint_coord_memLp i)
  have hci_sq_int : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => (ci i p) ^ 2) μjoint := by
    intro i
    exact (hci_memLp i).integrable_sq
  have hf_vec_int : Integrable
      (fun p : Vec d × Vec d => (p.1 : Vec d)) μjoint := by
    rw [integrable_pi_iff]
    exact hjoint_coord
  let hatT : Vec d × Vec d → Vec d :=
    condExp (posteriorSigma d) μjoint (fun p : Vec d × Vec d => p.1)
  have hhatT_int : Integrable hatT μjoint := by
    simpa [hatT] using (integrable_condExp (m := posteriorSigma d)
      (μ := μjoint) (f := fun p : Vec d × Vec d => p.1))
  have hhat_coord_int : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => hatT p i) μjoint := by
    intro i
    let proj_i : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
    simpa [proj_i] using
      (ContinuousLinearMap.integrable_comp proj_i hhatT_int)
  have hhat_set : ∀ (i : Fin d) (s : Set (Vec d × Vec d)),
      MeasurableSet[posteriorSigma d] s →
      ∫ p in s, hatT p i ∂μjoint = ∫ p in s, p.1 i ∂μjoint := by
    intro i s hs
    let proj_i : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hvec : ∫ p in s, hatT p ∂μjoint =
        ∫ p in s, (p.1 : Vec d) ∂μjoint := by
      exact setIntegral_condExp (m := posteriorSigma d) (μ := μjoint)
        hm_le hf_vec_int hs
    calc
      ∫ p in s, hatT p i ∂μjoint
          = proj_i (∫ p in s, hatT p ∂μjoint) := by
              simpa [proj_i] using
                ContinuousLinearMap.integral_comp_comm
                  (μ := μjoint.restrict s) proj_i hhatT_int.integrableOn
      _ = proj_i (∫ p in s, (p.1 : Vec d) ∂μjoint) := by rw [hvec]
      _ = ∫ p in s, p.1 i ∂μjoint := by
              simpa [proj_i] using
                (ContinuousLinearMap.integral_comp_comm
                  (μ := μjoint.restrict s) proj_i hf_vec_int.integrableOn).symm
  have hhat_eq_ci : ∀ i : Fin d,
      (fun p : Vec d × Vec d => hatT p i) =ᶠ[ae μjoint] ci i := by
    intro i
    have hhat_coord_meas :
        Measurable[posteriorSigma d] (fun p : Vec d × Vec d => hatT p i) := by
      exact (continuous_apply i).measurable.comp
        (stronglyMeasurable_condExp (m := posteriorSigma d) (μ := μjoint)
          (f := fun p : Vec d × Vec d => p.1)).measurable
    exact ae_eq_condExp_of_forall_setIntegral_eq
      (m := posteriorSigma d) (μ := μjoint) hm_le
      (f := fun p : Vec d × Vec d => p.1 i)
      (g := fun p : Vec d × Vec d => hatT p i)
      (hjoint_coord i)
      (fun s _ _ => (hhat_coord_int i).integrableOn)
      (fun s hs _ => hhat_set i s hs)
      hhat_coord_meas.aestronglyMeasurable
  have hM_coord : ∀ i : Fin d,
      (fun p : Vec d × Vec d => M p i) =ᶠ[ae μjoint] ci i := by
    intro i
    filter_upwards [hM, hhat_eq_ci i] with p hp hci
    have hp' : M p = hatT p := by simpa [hatT] using hp
    exact congrFun hp' i |>.trans hci
  have hM_coord_sq_int : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => (M p i) ^ 2) μjoint := by
    intro i
    refine (hci_sq_int i).congr ?_
    filter_upwards [hM_coord i] with p hp
    simp [hp]
  have hM_sq_int : Integrable
      (fun p : Vec d × Vec d => (eucNorm (M p)) ^ 2) μjoint := by
    have hsum := integrable_finset_sum (Finset.univ : Finset (Fin d))
      (fun i _ => hM_coord_sq_int i)
    simpa [hnorm_sq_eq] using hsum
  have hQ_expand : ∀ v : Vec d,
      eucDot v (H.mulVec v) = ∑ i : Fin d, ∑ j : Fin d, H i j * v i * v j := by
    intro v
    simp only [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hQ_nonneg : ∀ v : Vec d, 0 ≤ eucDot v (H.mulVec v) := by
    intro v
    simpa [eucDot, dotProduct] using hH_psd.dotProduct_mulVec_nonneg v
  let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => abs_nonneg (H i j)))
  have hQ_abs_le : ∀ v : Vec d,
      |eucDot v (H.mulVec v)| ≤ C * (eucNorm v) ^ 2 := by
    intro v
    have hpair : ∀ i j : Fin d,
        |v i * v j| ≤ (eucNorm v) ^ 2 := by
      intro i j
      rw [abs_mul]
      have hi := hcoord_sq_le v i
      have hj := hcoord_sq_le v j
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc
      |eucDot v (H.mulVec v)|
          = |∑ i : Fin d, ∑ j : Fin d, H i j * v i * v j| := by rw [hQ_expand v]
      _ ≤ ∑ i : Fin d, |∑ j : Fin d, H i j * v i * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j * v i * v j| := by
            exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * (eucNorm v) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ =>
              Finset.sum_le_sum (fun j _ => ?_))
            calc
              |H i j * v i * v j| = |H i j| * |v i| * |v j| := by
                    simp only [abs_mul, mul_assoc]
              _ ≤ |H i j| * (eucNorm v) ^ 2 := by
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left
                      (by simpa [abs_mul] using hpair i j)
                      (abs_nonneg (H i j))
      _ = C * (eucNorm v) ^ 2 := by
            dsimp [C]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
  have hM_vec_ae : M =ᶠ[ae μjoint] hatT := by
    filter_upwards [hM] with p hp
    simpa [hatT] using hp
  have hM_vec_aeStrong : AEStronglyMeasurable M μjoint :=
    hhatT_int.aestronglyMeasurable.congr hM_vec_ae.symm
  have hT_vec_aeStrong : AEStronglyMeasurable
      (fun p : Vec d × Vec d => (p.1 : Vec d)) μjoint :=
    (continuous_fst : Continuous (fun p : Vec d × Vec d => p.1)).aestronglyMeasurable
  have hdiff_vec_aeStrong : AEStronglyMeasurable
      (fun p : Vec d × Vec d => (p.1 - M p : Vec d)) μjoint :=
    hT_vec_aeStrong.sub hM_vec_aeStrong
  have hM_coord_aeStrong : ∀ i : Fin d,
      AEStronglyMeasurable (fun p : Vec d × Vec d => M p i) μjoint := by
    intro i
    exact (hci_memLp i).aestronglyMeasurable.congr (hM_coord i).symm
  have hM_coord_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => M p i) 2 μjoint := by
    intro i
    exact (memLp_two_iff_integrable_sq (hM_coord_aeStrong i)).2
      (hM_coord_sq_int i)
  have hDiff_coord_sq_int : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => (p.1 i - M p i) ^ 2) μjoint := by
    intro i
    exact ((hjoint_coord_memLp i).sub (hM_coord_memLp i)).integrable_sq
  have hDiff_sq_int : Integrable
      (fun p : Vec d × Vec d => (eucNorm (p.1 - M p)) ^ 2) μjoint := by
    have hsum := integrable_finset_sum (Finset.univ : Finset (Fin d))
      (fun i _ => hDiff_coord_sq_int i)
    simpa [hnorm_sq_eq] using hsum
  have hQ_cont : Continuous (fun v : Vec d => eucDot v (H.mulVec v)) := by
    simp only [eucDot, Matrix.mulVec, dotProduct]
    continuity
  have hQ_diff_aeStrong : AEStronglyMeasurable
      (fun p : Vec d × Vec d =>
        eucDot (p.1 - M p) (H.mulVec (p.1 - M p))) μjoint :=
    hQ_cont.comp_aestronglyMeasurable hdiff_vec_aeStrong
  have hQ_M_int : Integrable
      (fun p : Vec d × Vec d =>
        eucDot (p.1 - M p) (H.mulVec (p.1 - M p))) μjoint := by
    refine (hDiff_sq_int.const_mul C).mono' hQ_diff_aeStrong ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact hQ_abs_le (p.1 - M p)
  have hQ_hat_int : Integrable
      (fun p : Vec d × Vec d =>
        eucDot (p.1 - hatT p) (H.mulVec (p.1 - hatT p))) μjoint := by
    refine hQ_M_int.congr ?_
    filter_upwards [hM_vec_ae] with p hp
    rw [hp]
  have hrisk_nonneg : 0 ≤ posteriorRisk Sigma H pi := by
    have h := integral_nonneg (μ := μjoint)
      (f := fun p : Vec d × Vec d =>
        eucDot (p.1 - hatT p) (H.mulVec (p.1 - hatT p)))
      (fun p => hQ_nonneg (p.1 - hatT p))
    simpa [posteriorRisk, μjoint, hatT] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hM_sq_int
  · exact hQ_M_int
  · exact hrisk_nonneg
  · intro g hg hgb
    rcases hgb with ⟨R, hR0, hgR⟩
    have hg_amb : Measurable g := hg.mono hm_le le_rfl
    have hg_vec_aeStrong : AEStronglyMeasurable g μjoint :=
      hg_amb.aestronglyMeasurable
    have hg_coord_aeStrong : ∀ i : Fin d,
        AEStronglyMeasurable (fun p : Vec d × Vec d => g p i) μjoint := by
      intro i
      exact ((continuous_apply i).measurable.comp hg_amb).aestronglyMeasurable
    have hg_coord_sq_le : ∀ (i : Fin d) (p : Vec d × Vec d),
        (g p i) ^ 2 ≤ R ^ 2 := by
      intro i p
      have h1 := hcoord_sq_le (g p) i
      have hnorm_nonneg : 0 ≤ eucNorm (g p) := by
        unfold eucNorm
        exact Real.sqrt_nonneg _
      have h2 : (eucNorm (g p)) ^ 2 ≤ R ^ 2 := by
        nlinarith [hnorm_nonneg, hR0, hgR p]
      exact le_trans h1 h2
    have hTg_coord_sq_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => (p.1 i - g p i) ^ 2) μjoint := by
      intro i
      have hmajor : Integrable (fun p : Vec d × Vec d =>
          2 * (p.1 i) ^ 2 + 2 * R ^ 2) μjoint := by
        exact ((hjoint_coord_sq i).const_mul 2).add
          (integrable_const (2 * R ^ 2))
      have hT_ae : AEStronglyMeasurable
          (fun p : Vec d × Vec d => p.1 i) μjoint :=
        ((continuous_apply i).comp continuous_fst).aestronglyMeasurable
      have hdiff_ae : AEStronglyMeasurable
          (fun p : Vec d × Vec d => (p.1 i - g p i) ^ 2) μjoint :=
        (hT_ae.sub (hg_coord_aeStrong i)).pow 2
      refine hmajor.mono' hdiff_ae ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq := hg_coord_sq_le i p
      nlinarith [sq_nonneg (p.1 i + g p i)]
    have hTg_sq_int : Integrable
        (fun p : Vec d × Vec d => (eucNorm (p.1 - g p)) ^ 2) μjoint := by
      have hsum := integrable_finset_sum (Finset.univ : Finset (Fin d))
        (fun i _ => hTg_coord_sq_int i)
      simpa [hnorm_sq_eq] using hsum
    have hTg_vec_aeStrong : AEStronglyMeasurable
        (fun p : Vec d × Vec d => (p.1 - g p : Vec d)) μjoint :=
      hT_vec_aeStrong.sub hg_vec_aeStrong
    have hQ_Tg_aeStrong : AEStronglyMeasurable
        (fun p : Vec d × Vec d =>
          eucDot (p.1 - g p) (H.mulVec (p.1 - g p))) μjoint :=
      hQ_cont.comp_aestronglyMeasurable hTg_vec_aeStrong
    have hQ_Tg_int : Integrable
        (fun p : Vec d × Vec d =>
          eucDot (p.1 - g p) (H.mulVec (p.1 - g p))) μjoint := by
      refine (hTg_sq_int.const_mul C).mono' hQ_Tg_aeStrong ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hQ_abs_le (p.1 - g p)
    let U : Vec d × Vec d → Vec d := fun p => p.1 - M p
    let V : Vec d × Vec d → Vec d := fun p => M p - g p
    have hg_coord_sq_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => (g p i) ^ 2) μjoint := by
      intro i
      refine (integrable_const (R ^ 2)).mono' ((hg_coord_aeStrong i).pow 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hg_coord_sq_le i p
    have hg_coord_memLp : ∀ i : Fin d,
        MemLp (fun p : Vec d × Vec d => g p i) 2 μjoint := by
      intro i
      exact (memLp_two_iff_integrable_sq (hg_coord_aeStrong i)).2
        (hg_coord_sq_int i)
    have hU_coord_memLp : ∀ i : Fin d,
        MemLp (fun p : Vec d × Vec d => U p i) 2 μjoint := by
      intro i
      simpa [U] using (hjoint_coord_memLp i).sub (hM_coord_memLp i)
    have hV_coord_memLp : ∀ i : Fin d,
        MemLp (fun p : Vec d × Vec d => V p i) 2 μjoint := by
      intro i
      simpa [V] using (hM_coord_memLp i).sub (hg_coord_memLp i)
    have hUV_int : ∀ i j : Fin d,
        Integrable (fun p : Vec d × Vec d => U p i * V p j) μjoint := by
      intro i j
      have hmul := (hU_coord_memLp i).integrable_mul (hV_coord_memLp j)
      simpa [Pi.mul_apply] using hmul
    have hM_coord_m_aeStrong : ∀ i : Fin d,
        AEStronglyMeasurable[posteriorSigma d]
          (fun p : Vec d × Vec d => M p i) μjoint := by
      intro i
      have hci_m : AEStronglyMeasurable[posteriorSigma d] (ci i) μjoint :=
        (stronglyMeasurable_condExp (m := posteriorSigma d) (μ := μjoint)
          (f := fun p : Vec d × Vec d => p.1 i)).aestronglyMeasurable
      exact hci_m.congr (hM_coord i).symm
    have hg_coord_m : ∀ i : Fin d,
        AEStronglyMeasurable[posteriorSigma d]
          (fun p : Vec d × Vec d => g p i) μjoint := by
      intro i
      exact ((continuous_apply i).measurable.comp hg).aestronglyMeasurable
    have hV_coord_m_aeStrong : ∀ i : Fin d,
        AEStronglyMeasurable[posteriorSigma d]
          (fun p : Vec d × Vec d => V p i) μjoint := by
      intro i
      simpa [V] using (hM_coord_m_aeStrong i).sub (hg_coord_m i)
    have hUV_zero : ∀ i j : Fin d,
        ∫ p : Vec d × Vec d, U p i * V p j ∂μjoint = 0 := by
      intro i j
      let F : Lp ℝ 2 μjoint :=
        MemLp.toLp (fun p : Vec d × Vec d => p.1 i) (hjoint_coord_memLp i)
      let C : Lp ℝ 2 μjoint :=
        ↑((condExpL2 ℝ ℝ hm_le) F)
      let Vlp : Lp ℝ 2 μjoint :=
        MemLp.toLp (fun p : Vec d × Vec d => V p j) (hV_coord_memLp j)
      have hVlp_coe_m : AEStronglyMeasurable[posteriorSigma d]
          (fun p : Vec d × Vec d =>
            (Vlp : Vec d × Vec d → ℝ) p) μjoint := by
        have hcoeeq : (fun p : Vec d × Vec d =>
            (Vlp : Vec d × Vec d → ℝ) p) =ᶠ[ae μjoint]
            (fun p : Vec d × Vec d => V p j) :=
          MemLp.coeFn_toLp (hV_coord_memLp j)
        exact (hV_coord_m_aeStrong j).congr hcoeeq.symm
      have hinner : inner ℝ C Vlp = inner ℝ F Vlp := by
        exact inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ)
          hm_le F Vlp hVlp_coe_m
      have hint_eq :
          ∫ p : Vec d × Vec d,
            (C : Vec d × Vec d → ℝ) p *
              (Vlp : Vec d × Vec d → ℝ) p ∂μjoint =
          ∫ p : Vec d × Vec d,
            (F : Vec d × Vec d → ℝ) p *
              (Vlp : Vec d × Vec d → ℝ) p ∂μjoint := by
        have h := hinner
        rw [L2.inner_def, L2.inner_def] at h
        simpa [mul_comm] using h
      have hF_ae : (F : Vec d × Vec d → ℝ) =ᶠ[ae μjoint]
          (fun p : Vec d × Vec d => p.1 i) := by
        simpa [F] using MemLp.coeFn_toLp (hjoint_coord_memLp i)
      have hC_ae : (C : Vec d × Vec d → ℝ) =ᶠ[ae μjoint] ci i := by
        dsimp [C, ci]
        exact MemLp.condExpL2_ae_eq_condExp (m := posteriorSigma d)
          (μ := μjoint) hm_le (hjoint_coord_memLp i)
      have hV_ae : (Vlp : Vec d × Vec d → ℝ) =ᶠ[ae μjoint]
          (fun p : Vec d × Vec d => V p j) := by
        simpa [Vlp] using MemLp.coeFn_toLp (hV_coord_memLp j)
      have hInt_ciV :
          ∫ p : Vec d × Vec d, ci i p * V p j ∂μjoint =
          ∫ p : Vec d × Vec d, p.1 i * V p j ∂μjoint := by
        calc
          ∫ p : Vec d × Vec d, ci i p * V p j ∂μjoint
              = ∫ p : Vec d × Vec d,
                  (C : Vec d × Vec d → ℝ) p *
                    (Vlp : Vec d × Vec d → ℝ) p ∂μjoint := by
                  refine integral_congr_ae ?_
                  filter_upwards [hC_ae, hV_ae] with p hC hV
                  simp [hC, hV]
          _ = ∫ p : Vec d × Vec d,
                  (F : Vec d × Vec d → ℝ) p *
                    (Vlp : Vec d × Vec d → ℝ) p ∂μjoint := hint_eq
          _ = ∫ p : Vec d × Vec d, p.1 i * V p j ∂μjoint := by
                  refine integral_congr_ae ?_
                  filter_upwards [hF_ae, hV_ae] with p hF hV
                  simp [hF, hV]
      have hCiV_int : Integrable
          (fun p : Vec d × Vec d => ci i p * V p j) μjoint := by
        have hmul := (hci_memLp i).integrable_mul (hV_coord_memLp j)
        simpa [Pi.mul_apply] using hmul
      have hFV_int : Integrable
          (fun p : Vec d × Vec d => p.1 i * V p j) μjoint := by
        have hmul := (hjoint_coord_memLp i).integrable_mul (hV_coord_memLp j)
        simpa [Pi.mul_apply] using hmul
      have hInt_diff :
          ∫ p : Vec d × Vec d, (p.1 i - ci i p) * V p j ∂μjoint = 0 := by
        have hsub_int :
            ∫ p : Vec d × Vec d,
              (p.1 i * V p j - ci i p * V p j) ∂μjoint = 0 := by
          rw [integral_sub hFV_int hCiV_int, hInt_ciV, sub_self]
        have heq : (fun p : Vec d × Vec d =>
              (p.1 i - ci i p) * V p j) =
            (fun p : Vec d × Vec d =>
              p.1 i * V p j - ci i p * V p j) := by
          funext p
          ring
        rw [heq]
        exact hsub_int
      have hInt_U :
          ∫ p : Vec d × Vec d, U p i * V p j ∂μjoint = 0 := by
        have hae : (fun p : Vec d × Vec d => U p i * V p j) =ᶠ[ae μjoint]
            (fun p : Vec d × Vec d =>
              (p.1 i - ci i p) * V p j) := by
          filter_upwards [hM_coord i] with p hp
          simp [U, hp]
        rw [integral_congr_ae hae]
        exact hInt_diff
      exact hInt_U
    have hB_expand : ∀ (A B : Vec d × Vec d → Vec d)
        (p : Vec d × Vec d),
        eucDot (A p) (H.mulVec (B p)) =
          ∑ i : Fin d, ∑ j : Fin d, H i j * (A p i * B p j) := by
      intro A B p
      simp only [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have hVU_int : ∀ i j : Fin d,
        Integrable (fun p : Vec d × Vec d => V p i * U p j) μjoint := by
      intro i j
      have hcomm : (fun p : Vec d × Vec d => V p i * U p j) =
          (fun p : Vec d × Vec d => U p j * V p i) := by
        funext p
        ring
      rw [hcomm]
      exact hUV_int j i
    have hVU_zero : ∀ i j : Fin d,
        ∫ p : Vec d × Vec d, V p i * U p j ∂μjoint = 0 := by
      intro i j
      have hcomm : (fun p : Vec d × Vec d => V p i * U p j) =
          (fun p : Vec d × Vec d => U p j * V p i) := by
        funext p
        ring
      rw [hcomm]
      exact hUV_zero j i
    let B1 : Vec d × Vec d → ℝ :=
      fun p => eucDot (U p) (H.mulVec (V p))
    let B2 : Vec d × Vec d → ℝ :=
      fun p => eucDot (V p) (H.mulVec (U p))
    have hB1_int : Integrable B1 μjoint := by
      have hsum : Integrable (fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (U p i * V p j)) μjoint := by
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun i _ => ?_)
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun j _ => ?_)
        exact (hUV_int i j).const_mul (H i j)
      have hfun : (fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (U p i * V p j)) = B1 := by
        funext p
        exact (hB_expand U V p).symm
      rw [hfun] at hsum
      exact hsum
    have hB2_int : Integrable B2 μjoint := by
      have hsum : Integrable (fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (V p i * U p j)) μjoint := by
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun i _ => ?_)
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun j _ => ?_)
        exact (hVU_int i j).const_mul (H i j)
      have hfun : (fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (V p i * U p j)) = B2 := by
        funext p
        exact (hB_expand V U p).symm
      rw [hfun] at hsum
      exact hsum
    have hB1_zero : ∫ p : Vec d × Vec d, B1 p ∂μjoint = 0 := by
      have hrow_int : ∀ i : Fin d, Integrable
          (fun p : Vec d × Vec d =>
            ∑ j : Fin d, H i j * (U p i * V p j)) μjoint := by
        intro i
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun j _ => ?_)
        exact (hUV_int i j).const_mul (H i j)
      have hfun : B1 = fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (U p i * V p j) := by
        funext p
        exact hB_expand U V p
      rw [hfun]
      rw [integral_finset_sum (Finset.univ : Finset (Fin d))
        (fun i _ => hrow_int i)]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [integral_finset_sum (Finset.univ : Finset (Fin d))
        (fun j _ => (hUV_int i j).const_mul (H i j))]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [integral_const_mul, hUV_zero i j, mul_zero]
    have hB2_zero : ∫ p : Vec d × Vec d, B2 p ∂μjoint = 0 := by
      have hrow_int : ∀ i : Fin d, Integrable
          (fun p : Vec d × Vec d =>
            ∑ j : Fin d, H i j * (V p i * U p j)) μjoint := by
        intro i
        refine integrable_finset_sum (Finset.univ : Finset (Fin d))
          (fun j _ => ?_)
        exact (hVU_int i j).const_mul (H i j)
      have hfun : B2 = fun p : Vec d × Vec d =>
          ∑ i : Fin d, ∑ j : Fin d, H i j * (V p i * U p j) := by
        funext p
        exact hB_expand V U p
      rw [hfun]
      rw [integral_finset_sum (Finset.univ : Finset (Fin d))
        (fun i _ => hrow_int i)]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [integral_finset_sum (Finset.univ : Finset (Fin d))
        (fun j _ => (hVU_int i j).const_mul (H i j))]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [integral_const_mul, hVU_zero i j, mul_zero]
    have hV_sq_int : Integrable
        (fun p : Vec d × Vec d => (eucNorm (V p)) ^ 2) μjoint := by
      have hsum := integrable_finset_sum (Finset.univ : Finset (Fin d))
        (fun i _ => (hV_coord_memLp i).integrable_sq)
      simpa [hnorm_sq_eq] using hsum
    have hV_vec_aeStrong : AEStronglyMeasurable V μjoint :=
      hM_vec_aeStrong.sub hg_vec_aeStrong
    have hQ_V_aeStrong : AEStronglyMeasurable
        (fun p : Vec d × Vec d => eucDot (V p) (H.mulVec (V p))) μjoint :=
      hQ_cont.comp_aestronglyMeasurable hV_vec_aeStrong
    have hQ_V_int : Integrable
        (fun p : Vec d × Vec d => eucDot (V p) (H.mulVec (V p))) μjoint := by
      refine (hV_sq_int.const_mul C).mono' hQ_V_aeStrong ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hQ_abs_le (V p)
    have hQU_int : Integrable
        (fun p : Vec d × Vec d => eucDot (U p) (H.mulVec (U p))) μjoint := by
      simpa [U] using hQ_M_int
    have hdot_add_left : ∀ a b c : Vec d,
        eucDot (a + b) c = eucDot a c + eucDot b c := by
      intro a b c
      simp [eucDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hdot_add_right : ∀ a b c : Vec d,
        eucDot a (b + c) = eucDot a b + eucDot a c := by
      intro a b c
      simp [eucDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hmulVec_add : ∀ a b : Vec d,
        H.mulVec (a + b) = H.mulVec a + H.mulVec b := by
      intro a b
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
    have hQ_decomp : ∀ p : Vec d × Vec d,
        eucDot (p.1 - g p) (H.mulVec (p.1 - g p)) =
          eucDot (U p) (H.mulVec (U p)) +
            eucDot (V p) (H.mulVec (V p)) + (B1 p + B2 p) := by
      intro p
      have hsumUV : p.1 - g p = U p + V p := by
        dsimp [U, V]
        abel
      rw [hsumUV, hmulVec_add, hdot_add_right, hdot_add_left, hdot_add_left]
      dsimp [B1, B2]
      ring
    have hCross_int : Integrable (fun p : Vec d × Vec d => B1 p + B2 p) μjoint :=
      hB1_int.add hB2_int
    have hQUQV_int : Integrable
        (fun p : Vec d × Vec d =>
          eucDot (U p) (H.mulVec (U p)) +
            eucDot (V p) (H.mulVec (V p))) μjoint :=
      hQU_int.add hQ_V_int
    have hInt_decomp :
        ∫ p : Vec d × Vec d,
          eucDot (p.1 - g p) (H.mulVec (p.1 - g p)) ∂μjoint =
        ∫ p : Vec d × Vec d, eucDot (U p) (H.mulVec (U p)) ∂μjoint +
          ∫ p : Vec d × Vec d, eucDot (V p) (H.mulVec (V p)) ∂μjoint +
          ∫ p : Vec d × Vec d, (B1 p + B2 p) ∂μjoint := by
      rw [show (fun p : Vec d × Vec d =>
          eucDot (p.1 - g p) (H.mulVec (p.1 - g p))) =
        (fun p : Vec d × Vec d =>
          eucDot (U p) (H.mulVec (U p)) +
            eucDot (V p) (H.mulVec (V p)) + (B1 p + B2 p)) by
          funext p
          exact hQ_decomp p]
      rw [integral_add hQUQV_int hCross_int, integral_add hQU_int hQ_V_int]
    have hCross_zero : ∫ p : Vec d × Vec d, (B1 p + B2 p) ∂μjoint = 0 := by
      rw [integral_add hB1_int hB2_int, hB1_zero, hB2_zero, add_zero]
    have hTg_eq :
        ∫ p : Vec d × Vec d,
          eucDot (p.1 - g p) (H.mulVec (p.1 - g p)) ∂μjoint =
        ∫ p : Vec d × Vec d, eucDot (U p) (H.mulVec (U p)) ∂μjoint +
          ∫ p : Vec d × Vec d, eucDot (V p) (H.mulVec (V p)) ∂μjoint := by
      rw [hInt_decomp, hCross_zero, add_zero]
    have hrisk_eq : posteriorRisk Sigma H pi =
        ∫ p : Vec d × Vec d,
          eucDot (p.1 - M p) (H.mulVec (p.1 - M p)) ∂μjoint := by
      simp only [posteriorRisk, μjoint, hatT]
      refine integral_congr_ae ?_
      filter_upwards [hM_vec_ae] with p hp
      have hp' : M p =
          (jointMeasure Sigma pi)[
            fun q : Vec d × Vec d => q.1 | posteriorSigma d] p := by
        simpa [hatT, μjoint] using hp
      rw [← hp']
    have hQV_nonneg :
        0 ≤ ∫ p : Vec d × Vec d,
          eucDot (V p) (H.mulVec (V p)) ∂μjoint :=
      integral_nonneg (μ := μjoint)
        (f := fun p : Vec d × Vec d => eucDot (V p) (H.mulVec (V p)))
        (fun p => hQ_nonneg (V p))
    refine ⟨?_, ?_⟩
    · exact hQ_Tg_int
    · calc
        posteriorRisk Sigma H pi
            = ∫ p : Vec d × Vec d,
                eucDot (U p) (H.mulVec (U p)) ∂μjoint := by
                  simpa [U] using hrisk_eq
        _ ≤ ∫ p : Vec d × Vec d,
                eucDot (U p) (H.mulVec (U p)) ∂μjoint +
              ∫ p : Vec d × Vec d,
                eucDot (V p) (H.mulVec (V p)) ∂μjoint :=
                  le_add_of_nonneg_right hQV_nonneg
        _ = ∫ p : Vec d × Vec d,
              eucDot (p.1 - g p) (H.mulVec (p.1 - g p)) ∂μjoint :=
                  hTg_eq.symm
  /- @proof-region region.target-node.session.c24be4322bbebc33 end -/

end Statlib.Imported

