import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1976883623_27015b74_6792330a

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
theorem posterior_risk_le_trace_ad51e6fa : ∀ (d : ℕ)
    (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (M : ℝ) (hM : 0 < M)
    (pi : Measure (Vec d)) (hpi : Prior M pi),
    posteriorRisk Sigma H pi ≤ Matrix.trace (Sigma * H) := by
  /- @proof-region region.target-node.session.4c630858233d1983 begin -/
  intro d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd M hM pi hpi
  let μ : Measure (Vec d × Vec d) := jointMeasure Sigma pi
  let m : Vec d × Vec d → Vec d :=
    condExp (posteriorSigma d) μ (fun p : Vec d × Vec d => p.1)
  have hrepr : posteriorRisk Sigma H pi =
      ∫ p : Vec d × Vec d,
        eucDot (p.1 - m p) (H.mulVec (p.1 - m p)) ∂μ := rfl
  have hG := gaussian_vector_measure_coord_second_moments_27015b74 d Sigma hSigma_symm hSigma_pd
  haveI : IsProbabilityMeasure pi := hpi.1
  haveI : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma) := hG.1
  have hμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure
      (Measure.prod pi
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma))
    infer_instance
  haveI : IsProbabilityMeasure μ := hμ
  have heucDot_cont : Continuous (fun x : Vec d => eucDot x x) := by
    unfold eucDot
    exact continuous_finset_sum _
      (fun i _ => (continuous_apply i).mul (continuous_apply i))
  have hcont : Continuous (eucNorm : Vec d → ℝ) :=
    Real.continuous_sqrt.comp heucDot_cont
  have hball_meas : MeasurableSet (localBall M) :=
    hcont.measurable measurableSet_Iic
  have hT_ball : ∀ᵐ p ∂μ, p.1 ∈ localBall M := by
    rw [MeasureTheory.ae_iff]
    have hpre_meas : MeasurableSet {p : Vec d × Vec d | p.1 ∈ localBall M} :=
      hball_meas.preimage measurable_fst
    have hset : μ {p : Vec d × Vec d | p.1 ∈ localBall M} = 1 := by
      change (Measure.prod pi
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)) _ = 1
      have hpre_eq : {p : Vec d × Vec d | p.1 ∈ localBall M} =
          localBall M ×ˢ (Set.univ : Set (Vec d)) := by
        ext p
        simp
      rw [hpre_eq, Measure.prod_prod, hpi.2]
      simp
    have hcompl : μ {p : Vec d × Vec d | ¬ p.1 ∈ localBall M} = 0 := by
      have heq : {p : Vec d × Vec d | ¬ p.1 ∈ localBall M} =
          {p : Vec d × Vec d | p.1 ∈ localBall M}ᶜ := rfl
      rw [heq, measure_compl hpre_meas (measure_ne_top μ _), measure_univ, hset]
      simp
    exact hcompl
  have hT_bdd : ∀ j : Fin d, ∀ᵐ p ∂μ, |p.1 j| ≤ M := by
    intro j
    filter_upwards [hT_ball] with p hp
    have hsum : p.1 j * p.1 j ≤ ∑ i : Fin d, p.1 i * p.1 i := by
      refine Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin d => p.1 i * p.1 i) ?_ (Finset.mem_univ j)
      intro i _
      exact mul_self_nonneg _
    have hroot : |p.1 j| ≤ eucNorm p.1 := by
      have hle : Real.sqrt (p.1 j * p.1 j) ≤ Real.sqrt (eucDot p.1 p.1) :=
        Real.sqrt_le_sqrt hsum
      have hsqrt : Real.sqrt (p.1 j * p.1 j) = |p.1 j| := by
        rw [← pow_two, Real.sqrt_sq_eq_abs]
      rw [hsqrt] at hle
      simpa [eucNorm] using hle
    exact hroot.trans hp
  have hT_memLp : ∀ j : Fin d,
      MemLp (fun p : Vec d × Vec d => p.1 j) 2 μ := by
    intro j
    refine MemLp.of_bound (f := fun p : Vec d × Vec d => p.1 j) ?_ M ?_
    · exact ((continuous_apply j).comp continuous_fst).aestronglyMeasurable
    · filter_upwards [hT_bdd j] with p hp
      simpa [Real.norm_eq_abs] using hp
  have hZ_memLp : ∀ j : Fin d,
      MemLp (fun p : Vec d × Vec d => p.2 j) 2 μ := by
    intro j
    simpa [μ, jointMeasure] using (hG.2.1 j).comp_snd pi
  have hZ_moment : ∀ i j : Fin d,
      ∫ p : Vec d × Vec d, p.2 i * p.2 j ∂μ = Sigma i j := by
    intro i j
    have h1 : MemLp (fun p : Vec d × Vec d => p.2 i) 2
        (Measure.prod pi
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)) := (hG.2.1 i).comp_snd pi
    have h2 : MemLp (fun p : Vec d × Vec d => p.2 j) 2
        (Measure.prod pi
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)) := (hG.2.1 j).comp_snd pi
    have hint : Integrable (fun p : Vec d × Vec d => p.2 i * p.2 j)
        (Measure.prod pi
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)) := by
      simpa [Pi.mul_apply] using h1.integrable_mul h2
    calc
      ∫ p : Vec d × Vec d, p.2 i * p.2 j ∂μ
          = ∫ p : Vec d × Vec d, p.2 i * p.2 j ∂
              (Measure.prod pi
                (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma)) := rfl
      _ = ∫ y : Vec d,
            ∫ x : Vec d, y i * y j ∂pi ∂
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) :=
          integral_prod_symm (fun p : Vec d × Vec d => p.2 i * p.2 j) hint
      _ = ∫ y : Vec d, y i * y j ∂
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) := by
          simp
      _ = Sigma i j := hG.2.2 i j
  have hT_coord_int : ∀ j : Fin d,
      Integrable (fun p : Vec d × Vec d => p.1 j) μ := by
    intro j
    exact (hT_memLp j).integrable (by norm_num)
  have hT_int : Integrable (fun p : Vec d × Vec d => p.1) μ :=
    integrable_pi_iff.mpr hT_coord_int
  have hm_coord : ∀ i : Fin d,
      (fun p : Vec d × Vec d => m p i) =ᵐ[μ]
        (fun p => condExp (posteriorSigma d) μ (fun q => q.1 i) p) := by
    intro i
    have hcomm := ContinuousLinearMap.comp_condExp_comm
      (μ := μ) (f := fun p : Vec d × Vec d => p.1) (m := posteriorSigma d)
      hT_int (ContinuousLinearMap.proj i)
    simpa [m, Function.comp] using hcomm
  have hm_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => m p i) 2 μ := by
    intro i
    have hcond_mem : MemLp
        (fun p : Vec d × Vec d =>
          condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => q.1 i) p) 2 μ :=
      (hT_memLp i).condExp
    exact hcond_mem.ae_eq (hm_coord i).symm
  have hu_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => p.1 i - m p i) 2 μ := by
    intro i
    exact (hT_memLp i).sub (hm_memLp i)
  have hv_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => (p.1 i + p.2 i) - m p i) 2 μ := by
    intro i
    exact ((hT_memLp i).add (hZ_memLp i)).sub (hm_memLp i)
  have hw_memLp : ∀ i : Fin d,
      MemLp (fun p : Vec d × Vec d => -p.2 i) 2 μ := by
    intro i
    exact (hZ_memLp i).neg
  have hm_sm : ∀ i : Fin d,
      StronglyMeasurable[posteriorSigma d] (fun p : Vec d × Vec d => m p i) := by
    intro i
    have hms : StronglyMeasurable[posteriorSigma d] m := stronglyMeasurable_condExp
    exact (continuous_apply i).comp_stronglyMeasurable hms
  have hY_sm : ∀ i : Fin d,
      StronglyMeasurable[posteriorSigma d]
        (fun p : Vec d × Vec d => p.1 i + p.2 i) := by
    intro i
    rw [stronglyMeasurable_iff_measurable]
    have hmeas : Measurable[posteriorSigma d]
        (fun p : Vec d × Vec d => (p.1 + p.2) i) :=
      (continuous_apply i).measurable.comp
        (comap_measurable (fun p : Vec d × Vec d => p.1 + p.2))
    simpa [Pi.add_apply] using hmeas
  have hm_le : posteriorSigma d ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) :=
    measurable_iff_comap_le.mp (continuous_fst.add continuous_snd).measurable
  have hZ_coord_int : ∀ j : Fin d,
      Integrable (fun p : Vec d × Vec d => p.2 j) μ := by
    intro j
    exact (hZ_memLp j).integrable (by norm_num)
  have hY_coord_int : ∀ i : Fin d,
      Integrable (fun p : Vec d × Vec d => p.1 i + p.2 i) μ := by
    intro i
    exact (hT_coord_int i).add (hZ_coord_int i)
  have hv_sm : ∀ j : Fin d,
      StronglyMeasurable[posteriorSigma d]
        (fun p : Vec d × Vec d => (p.1 j + p.2 j) - m p j) := by
    intro j
    exact (hY_sm j).sub (hm_sm j)
  have hT_cond : ∀ i : Fin d,
      condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => q.1 i) =ᵐ[μ]
        (fun p : Vec d × Vec d => m p i) := by
    intro i
    exact (hm_coord i).symm
  have hY_cond : ∀ j : Fin d,
      condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => q.1 j + q.2 j) =ᵐ[μ]
        (fun p : Vec d × Vec d => p.1 j + p.2 j) := by
    intro j
    filter_upwards with p
    exact congrFun
      (condExp_of_stronglyMeasurable (μ := μ) hm_le (hY_sm j) (hY_coord_int j)) p
  have hw_cond : ∀ i : Fin d,
      condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => -q.2 i) =ᵐ[μ]
        (fun p : Vec d × Vec d => -((p.1 i + p.2 i) - m p i)) := by
    intro i
    have hsub := MeasureTheory.condExp_sub
      (m₀ := (inferInstance : MeasurableSpace (Vec d × Vec d))) (μ := μ)
      (f := fun p : Vec d × Vec d => p.1 i)
      (g := fun p : Vec d × Vec d => p.1 i + p.2 i)
      (hT_coord_int i) (hY_coord_int i) (posteriorSigma d)
    have hsub' : condExp (posteriorSigma d) μ
        (fun p : Vec d × Vec d => p.1 i - (p.1 i + p.2 i)) =ᵐ[μ]
        (fun p : Vec d × Vec d => m p i - (p.1 i + p.2 i)) := by
      refine hsub.trans ?_
      filter_upwards [hT_cond i, hY_cond i] with p hpT hpY
      simp [hpT, hpY]
    have hfun : (fun p : Vec d × Vec d => -p.2 i) =
        (fun p : Vec d × Vec d => p.1 i - (p.1 i + p.2 i)) := by
      funext p
      ring
    rw [hfun]
    refine hsub'.trans ?_
    filter_upwards with p
    ring
  have hww_int : ∀ i j : Fin d,
      Integrable (fun p : Vec d × Vec d => (-p.2 i) * (-p.2 j)) μ := by
    intro i j
    have htmp := (hw_memLp i).integrable_mul (hw_memLp j)
    have hfun : ((fun p : Vec d × Vec d => -p.2 i) *
        (fun p : Vec d × Vec d => -p.2 j)) =
        (fun p => (-p.2 i) * (-p.2 j)) := by
      funext p
      simp
    rw [hfun] at htmp
    exact htmp
  have hwv_int : ∀ i j : Fin d,
      Integrable (fun p : Vec d × Vec d =>
        (-p.2 i) * ((p.1 j + p.2 j) - m p j)) μ := by
    intro i j
    have htmp := (hw_memLp i).integrable_mul (hv_memLp j)
    have hfun : ((fun p : Vec d × Vec d => -p.2 i) *
        (fun p : Vec d × Vec d => (p.1 j + p.2 j) - m p j)) =
        (fun p => (-p.2 i) * ((p.1 j + p.2 j) - m p j)) := by
      funext p
      simp
    rw [hfun] at htmp
    exact htmp
  have hvw_int : ∀ i j : Fin d,
      Integrable (fun p : Vec d × Vec d =>
        ((p.1 i + p.2 i) - m p i) * (-p.2 j)) μ := by
    intro i j
    have htmp := (hv_memLp i).integrable_mul (hw_memLp j)
    have hfun : ((fun p : Vec d × Vec d => (p.1 i + p.2 i) - m p i) *
        (fun p : Vec d × Vec d => -p.2 j)) =
        (fun p => ((p.1 i + p.2 i) - m p i) * (-p.2 j)) := by
      funext p
      simp
    rw [hfun] at htmp
    exact htmp
  have hvv_int : ∀ i j : Fin d,
      Integrable (fun p : Vec d × Vec d =>
        ((p.1 i + p.2 i) - m p i) * ((p.1 j + p.2 j) - m p j)) μ := by
    intro i j
    have htmp := (hv_memLp i).integrable_mul (hv_memLp j)
    have hfun : ((fun p : Vec d × Vec d => (p.1 i + p.2 i) - m p i) *
        (fun p : Vec d × Vec d => (p.1 j + p.2 j) - m p j)) =
        (fun p => ((p.1 i + p.2 i) - m p i) * ((p.1 j + p.2 j) - m p j)) := by
      funext p
      simp
    rw [hfun] at htmp
    exact htmp
  have horth : ∀ i j : Fin d,
      ∫ p : Vec d × Vec d,
          (-p.2 i) * ((p.1 j + p.2 j) - m p j) ∂μ =
        -∫ p : Vec d × Vec d,
          ((p.1 i + p.2 i) - m p i) * ((p.1 j + p.2 j) - m p j) ∂μ := by
    intro i j
    have hwi_int : Integrable (fun p : Vec d × Vec d => -p.2 i) μ := by
      exact (hw_memLp i).integrable (by norm_num)
    have hcm := MeasureTheory.condExp_mul_of_stronglyMeasurable_right
      (μ := μ) (m := posteriorSigma d)
      (f := fun p : Vec d × Vec d => -p.2 i)
      (g := fun p : Vec d × Vec d => (p.1 j + p.2 j) - m p j)
      (hv_sm j) (hwv_int i j) hwi_int
    calc
      ∫ p : Vec d × Vec d,
          (-p.2 i) * ((p.1 j + p.2 j) - m p j) ∂μ
          = ∫ p : Vec d × Vec d,
              condExp (posteriorSigma d) μ
                (fun q : Vec d × Vec d =>
                  (-q.2 i) * ((q.1 j + q.2 j) - m q j)) p ∂μ :=
            (MeasureTheory.integral_condExp (μ := μ) (m := posteriorSigma d)
              (f := fun q : Vec d × Vec d =>
                (-q.2 i) * ((q.1 j + q.2 j) - m q j)) hm_le).symm
      _ = ∫ p : Vec d × Vec d,
              condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => -q.2 i) p *
                ((p.1 j + p.2 j) - m p j) ∂μ :=
            integral_congr_ae hcm
      _ = ∫ p : Vec d × Vec d,
              (-((p.1 i + p.2 i) - m p i)) *
                ((p.1 j + p.2 j) - m p j) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hw_cond i] with p hp
            rw [hp]
      _ = -∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ := by
            have hnegfun : (fun p : Vec d × Vec d =>
                (-((p.1 i + p.2 i) - m p i)) *
                  ((p.1 j + p.2 j) - m p j)) =
                -(fun p : Vec d × Vec d =>
                  ((p.1 i + p.2 i) - m p i) *
                    ((p.1 j + p.2 j) - m p j)) := by
              funext p
              change (-(((p.1 i + p.2 i) - m p i))) *
                  (((p.1 j + p.2 j) - m p j)) =
                -((((p.1 i + p.2 i) - m p i)) *
                  (((p.1 j + p.2 j) - m p j)))
              ring
            rw [hnegfun]
            exact integral_neg _
  have horth2 : ∀ i j : Fin d,
      ∫ p : Vec d × Vec d,
          ((p.1 i + p.2 i) - m p i) * (-p.2 j) ∂μ =
        -∫ p : Vec d × Vec d,
          ((p.1 i + p.2 i) - m p i) * ((p.1 j + p.2 j) - m p j) ∂μ := by
    intro i j
    have h1 := horth j i
    calc
      ∫ p : Vec d × Vec d,
          ((p.1 i + p.2 i) - m p i) * (-p.2 j) ∂μ
          = ∫ p : Vec d × Vec d,
              (-p.2 j) * ((p.1 i + p.2 i) - m p i) ∂μ := by
            apply integral_congr_ae
            filter_upwards with p
            ring
      _ = -∫ p : Vec d × Vec d,
              ((p.1 j + p.2 j) - m p j) *
                ((p.1 i + p.2 i) - m p i) ∂μ := h1
      _ = -∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ := by
            congr 1
            apply integral_congr_ae
            filter_upwards with p
            ring
  have huu_int : ∀ i j : Fin d,
      Integrable (fun p : Vec d × Vec d =>
        (p.1 i - m p i) * (p.1 j - m p j)) μ := by
    intro i j
    have htmp := (hu_memLp i).integrable_mul (hu_memLp j)
    have hfun : ((fun p : Vec d × Vec d => p.1 i - m p i) *
        (fun p : Vec d × Vec d => p.1 j - m p j)) =
        (fun p => (p.1 i - m p i) * (p.1 j - m p j)) := by
      funext p
      simp
    rw [hfun] at htmp
    exact htmp
  have hAB : ∀ i j : Fin d,
      ∫ p : Vec d × Vec d,
          (p.1 i - m p i) * (p.1 j - m p j) ∂μ =
        ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ -
          ∫ p : Vec d × Vec d,
            ((p.1 i + p.2 i) - m p i) * ((p.1 j + p.2 j) - m p j) ∂μ := by
    intro i j
    have h12 : Integrable (fun p : Vec d × Vec d =>
        (-p.2 i) * (-p.2 j) +
          (-p.2 i) * ((p.1 j + p.2 j) - m p j)) μ :=
      (hww_int i j).add (hwv_int i j)
    have h123 : Integrable (fun p : Vec d × Vec d =>
        (-p.2 i) * (-p.2 j) +
          (-p.2 i) * ((p.1 j + p.2 j) - m p j) +
          ((p.1 i + p.2 i) - m p i) * (-p.2 j)) μ :=
      h12.add (hvw_int i j)
    calc
      ∫ p : Vec d × Vec d,
          (p.1 i - m p i) * (p.1 j - m p j) ∂μ
          = ∫ p : Vec d × Vec d,
              (-p.2 i) * (-p.2 j) +
                (-p.2 i) * ((p.1 j + p.2 j) - m p j) +
                ((p.1 i + p.2 i) - m p i) * (-p.2 j) +
                (((p.1 i + p.2 i) - m p i) *
                  ((p.1 j + p.2 j) - m p j)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with p
            ring
      _ = (∫ p : Vec d × Vec d,
              (-p.2 i) * (-p.2 j) +
                (-p.2 i) * ((p.1 j + p.2 j) - m p j) +
                ((p.1 i + p.2 i) - m p i) * (-p.2 j) ∂μ) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ) :=
            integral_add h123 (hvv_int i j)
      _ = ((∫ p : Vec d × Vec d,
              (-p.2 i) * (-p.2 j) +
                (-p.2 i) * ((p.1 j + p.2 j) - m p j) ∂μ) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) * (-p.2 j) ∂μ)) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ) := by
            rw [integral_add h12 (hvw_int i j)]
      _ = (((∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ) +
            (∫ p : Vec d × Vec d,
              (-p.2 i) * ((p.1 j + p.2 j) - m p j) ∂μ)) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) * (-p.2 j) ∂μ)) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ) := by
            rw [integral_add (hww_int i j) (hwv_int i j)]
      _ = (((∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ) +
            (-∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ)) +
            (-∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ)) +
            (∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ) := by
            rw [horth i j, horth2 i j]
      _ = ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ -
            ∫ p : Vec d × Vec d,
              ((p.1 i + p.2 i) - m p i) *
                ((p.1 j + p.2 j) - m p j) ∂μ := by
            ring
  have integral_q : ∀ (z : Vec d × Vec d → Vec d),
      (∀ i j : Fin d,
        Integrable (fun p : Vec d × Vec d => z p i * z p j) μ) →
      ∫ p : Vec d × Vec d, eucDot (z p) (H.mulVec (z p)) ∂μ =
        ∑ i : Fin d, ∑ j : Fin d,
          H i j * ∫ p : Vec d × Vec d, z p i * z p j ∂μ := by
    intro z hz
    have hpt : (fun p : Vec d × Vec d =>
        eucDot (z p) (H.mulVec (z p))) =
        (fun p => ∑ i : Fin d, ∑ j : Fin d,
          H i j * (z p i * z p j)) := by
      funext p
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm]
    rw [hpt]
    rw [integral_finset_sum Finset.univ]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum Finset.univ]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul]
      · intro j _
        exact (hz i j).const_mul (H i j)
    · intro i _
      exact integrable_finset_sum Finset.univ
        (fun j _ => (hz i j).const_mul (H i j))
  have hQu := integral_q (fun p : Vec d × Vec d => p.1 - m p)
    (fun i j => huu_int i j)
  have hQv := integral_q (fun p : Vec d × Vec d => (p.1 + p.2) - m p)
    (fun i j => hvv_int i j)
  have hQw := integral_q (fun p : Vec d × Vec d => -p.2)
    (fun i j => hww_int i j)
  have hQu' :
      ∫ p : Vec d × Vec d,
          eucDot (p.1 - m p) (H.mulVec (p.1 - m p)) ∂μ =
        ∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            (p.1 i - m p i) * (p.1 j - m p j) ∂μ := by
    simpa using hQu
  have hQv' :
      ∫ p : Vec d × Vec d,
          eucDot ((p.1 + p.2) - m p) (H.mulVec ((p.1 + p.2) - m p)) ∂μ =
        ∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            ((p.1 i + p.2 i) - m p i) *
              ((p.1 j + p.2 j) - m p j) ∂μ := by
    simpa using hQv
  have hC : ∀ i j : Fin d,
      ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ = Sigma i j := by
    intro i j
    have heq : (fun p : Vec d × Vec d => (-p.2 i) * (-p.2 j)) =
        (fun p => p.2 i * p.2 j) := by
      funext p
      ring
    rw [heq]
    exact hZ_moment i j
  have hqw_sigma : ∫ p : Vec d × Vec d,
      eucDot (-p.2) (H.mulVec (-p.2)) ∂μ =
        ∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j := by
    rw [hQw]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simpa using hC i j
  have htrace : (∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j) =
      Matrix.trace (Sigma * H) := by
    have hsymm : ∀ i j : Fin d, Sigma i j = Sigma j i := by
      intro i j
      have h := congrFun (congrFun hSigma_symm j) i
      simpa [Matrix.transpose_apply] using h
    calc
      (∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j)
          = ∑ i : Fin d, ∑ j : Fin d, H i j * Sigma j i := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hsymm i j]
      _ = ∑ i : Fin d, ∑ j : Fin d, Sigma j i * H i j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_comm]
      _ = ∑ j : Fin d, ∑ i : Fin d, Sigma j i * H i j := by
            rw [Finset.sum_comm]
      _ = Matrix.trace (Sigma * H) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hq_v_nonneg : ∀ p : Vec d × Vec d,
      0 ≤ eucDot ((p.1 + p.2) - m p) (H.mulVec ((p.1 + p.2) - m p)) := by
    intro p
    have h := hH_psd.dotProduct_mulVec_nonneg ((p.1 + p.2) - m p)
    simpa [eucDot, dotProduct] using h
  have hB_nonneg :
      0 ≤ ∑ i : Fin d, ∑ j : Fin d, H i j *
        ∫ p : Vec d × Vec d,
          ((p.1 i + p.2 i) - m p i) *
            ((p.1 j + p.2 j) - m p j) ∂μ := by
    rw [← hQv']
    exact integral_nonneg (fun p => hq_v_nonneg p)
  have hAB_sum :
      (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            (p.1 i - m p i) * (p.1 j - m p j) ∂μ) =
        (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ) -
        (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            ((p.1 i + p.2 i) - m p i) *
              ((p.1 j + p.2 j) - m p j) ∂μ) := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            (p.1 i - m p i) * (p.1 j - m p j) ∂μ)
          = ∑ i : Fin d, ∑ j : Fin d,
              (H i j *
                  ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ -
                H i j *
                  ∫ p : Vec d × Vec d,
                    ((p.1 i + p.2 i) - m p i) *
                      ((p.1 j + p.2 j) - m p j) ∂μ) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hAB i j, mul_sub]
      _ = (∑ i : Fin d, ∑ j : Fin d, H i j *
              ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ) -
            (∑ i : Fin d, ∑ j : Fin d, H i j *
              ∫ p : Vec d × Vec d,
                ((p.1 i + p.2 i) - m p i) *
                  ((p.1 j + p.2 j) - m p j) ∂μ) := by
            simp_rw [Finset.sum_sub_distrib]
  have hCsum_sigma :
      (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ) =
        ∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hC i j]
  have hmain_le :
      (∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d,
            (p.1 i - m p i) * (p.1 j - m p j) ∂μ) ≤
        ∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ := by
    rw [hAB_sum]
    linarith [hB_nonneg]
  rw [hrepr]
  calc
    ∫ p : Vec d × Vec d,
        eucDot (p.1 - m p) (H.mulVec (p.1 - m p)) ∂μ
        = ∑ i : Fin d, ∑ j : Fin d, H i j *
            ∫ p : Vec d × Vec d,
              (p.1 i - m p i) * (p.1 j - m p j) ∂μ := hQu'
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, H i j *
          ∫ p : Vec d × Vec d, (-p.2 i) * (-p.2 j) ∂μ := hmain_le
    _ = ∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j := hCsum_sigma
    _ = Matrix.trace (Sigma * H) := htrace
  /- @proof-region region.target-node.session.4c630858233d1983 end -/

end Statlib.Imported

