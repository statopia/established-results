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
theorem posterior_cond_exp_measurable_bounded_factor_30857a27 : ∀ (d : ℕ) (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hSigma : Sigma.transpose = Sigma)
    (tau : Measure (Vec d)) (htau : Prior M tau),
    ∃ g : Vec d → Vec d,
      Measurable g ∧
      (∀ᵐ p ∂(jointMeasure Sigma tau),
        condExp (posteriorSigma d) (jointMeasure Sigma tau)
            (fun q : Vec d × Vec d => q.1) p = g (p.1 + p.2)) ∧
      (∀ (y : Vec d) (j : Fin d), |g y j| ≤ M) := by
  /- @proof-region region.target-node.session.4933353a98158cc8 begin -/
  intro d M hM Sigma hSigma tau htau
  let s : Vec d × Vec d → Vec d := fun p => p.1 + p.2
  let μ : Measure (Vec d × Vec d) := jointMeasure Sigma tau
  let h : Vec d × Vec d → Vec d := condExp (posteriorSigma d) μ (fun q : Vec d × Vec d => q.1)
  have htau_prob : IsProbabilityMeasure tau := htau.1
  by_cases hPSD : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef
  · have hGauss_prob :
        IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hPSD]
      apply MeasureTheory.Measure.isProbabilityMeasure_map
      measurability
    have hμ_prob : IsProbabilityMeasure μ := by
      dsimp [μ, jointMeasure]
      infer_instance
    haveI : IsProbabilityMeasure μ := hμ_prob
    have hball_coord : ∀ {t : Vec d}, t ∈ localBall M → ∀ j : Fin d, |t j| ≤ M := by
      intro t ht j
      dsimp [localBall] at ht
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ t i * t i := by
        intro i _
        nlinarith [sq_nonneg (t i)]
      have hsingle : t j * t j ≤ ∑ i : Fin d, t i * t i := by
        simpa using Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin d))) hnonneg (Finset.mem_univ j)
      have hsingle' : t j ^ 2 ≤ eucDot t t := by
        rw [eucDot]
        simpa [pow_two] using hsingle
      have h1 : |t j| ≤ Real.sqrt (eucDot t t) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsingle'
      simpa [eucNorm] using h1.trans ht
    have hball_meas : MeasurableSet (localBall (d := d) M) := by
      dsimp [localBall, eucNorm, eucDot]
      measurability
    have htau_ae_ball : ∀ᵐ t ∂tau, t ∈ localBall M := by
      rw [MeasureTheory.ae_iff]
      have hcompl : tau (localBall M)ᶜ = 0 := by
        rw [MeasureTheory.measure_compl hball_meas (measure_ne_top tau _)]
        rw [htau_prob.measure_univ, htau.2]
        norm_num
      simpa using hcompl
    have hae_ball_prod : ∀ᵐ p ∂jointMeasure Sigma tau, p.1 ∈ localBall M := by
      have hm : MeasurableSet {p : Vec d × Vec d | p.1 ∈ localBall M} :=
        hball_meas.preimage measurable_fst
      rw [jointMeasure, MeasureTheory.Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [htau_ae_ball] with x hx
      filter_upwards with y
      exact hx
    have hcoord_ae : ∀ᵐ p ∂μ, ∀ j : Fin d, |p.1 j| ≤ M := by
      filter_upwards [hae_ball_prod] with p hp j
      exact hball_coord hp j
    have hcoord_int : ∀ j : Fin d, Integrable (fun p : Vec d × Vec d => p.1 j) μ := by
      intro j
      refine MeasureTheory.Integrable.of_bound ?_ M ?_
      · measurability
      · filter_upwards [hcoord_ae] with p hp
        simpa using hp j
    have hfst_int : Integrable (fun q : Vec d × Vec d => q.1) μ := by
      rw [MeasureTheory.integrable_pi_iff]
      exact hcoord_int
    have hm_le : posteriorSigma d ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) := by
      dsimp [posteriorSigma]
      exact measurable_iff_comap_le.mp (by
        measurability : Measurable (fun p : Vec d × Vec d => p.1 + p.2))
    have hcoord_cond_ae : ∀ j : Fin d,
        (fun p : Vec d × Vec d => h p j) =ᵐ[μ]
          condExp (posteriorSigma d) μ (fun p : Vec d × Vec d => p.1 j) := by
      intro j
      simpa [h] using
        (ContinuousLinearMap.comp_condExp_comm (m := posteriorSigma d) (μ := μ)
          hfst_int (ContinuousLinearMap.proj j))
    have hcond_upper : ∀ j : Fin d,
        condExp (posteriorSigma d) μ (fun p : Vec d × Vec d => p.1 j) ≤ᵐ[μ]
          (fun _ => M) := by
      intro j
      have hle_ae : (fun p : Vec d × Vec d => p.1 j) ≤ᵐ[μ] (fun _ => M) := by
        filter_upwards [hcoord_ae] with p hp
        exact (abs_le.mp (hp j)).2
      have hmono := MeasureTheory.condExp_mono (m := posteriorSigma d) (μ := μ)
        (f := fun p : Vec d × Vec d => p.1 j) (g := fun _ => M)
        (hcoord_int j) (integrable_const (μ := μ) M) hle_ae
      simpa [MeasureTheory.condExp_const (m := posteriorSigma d) (μ := μ) hm_le M] using hmono
    have hcond_lower : ∀ j : Fin d,
        (fun _ : Vec d × Vec d => -M) ≤ᵐ[μ]
          condExp (posteriorSigma d) μ (fun p : Vec d × Vec d => p.1 j) := by
      intro j
      have hle_ae : (fun _ : Vec d × Vec d => -M) ≤ᵐ[μ] (fun p : Vec d × Vec d => p.1 j) := by
        filter_upwards [hcoord_ae] with p hp
        exact (abs_le.mp (hp j)).1
      have hmono := MeasureTheory.condExp_mono (m := posteriorSigma d) (μ := μ)
        (f := fun _ : Vec d × Vec d => -M) (g := fun p : Vec d × Vec d => p.1 j)
        (integrable_const (μ := μ) (-M)) (hcoord_int j) hle_ae
      simpa [MeasureTheory.condExp_const (m := posteriorSigma d) (μ := μ) hm_le (-M)] using hmono
    have hscalar_ae : ∀ j : Fin d, ∀ᵐ p ∂μ,
        |condExp (posteriorSigma d) μ (fun p : Vec d × Vec d => p.1 j) p| ≤ M := by
      intro j
      filter_upwards [hcond_lower j, hcond_upper j] with p hp_low hp_up
      exact abs_le.mpr ⟨hp_low, hp_up⟩
    have hh_coord_ae : ∀ j : Fin d, ∀ᵐ p ∂μ, |h p j| ≤ M := by
      intro j
      filter_upwards [hcoord_cond_ae j, hscalar_ae j] with p hce hbd
      simpa [hce] using hbd
    have hh_bounded_ae : ∀ᵐ p ∂μ, ∀ j : Fin d, |h p j| ≤ M := by
      rw [Filter.eventually_all]
      exact hh_coord_ae
    let sec : Vec d → Vec d × Vec d := fun y => (y, 0)
    have hsec_s : ∀ y : Vec d, s (sec y) = y := by
      intro y
      simp [s, sec]
    have hh_strong : StronglyMeasurable[posteriorSigma d] h := by
      dsimp [h]
      exact MeasureTheory.stronglyMeasurable_condExp
    have hh_meas : Measurable[posteriorSigma d] h := hh_strong.measurable
    have hsec_meas :
        @Measurable (Vec d) (Vec d × Vec d) inferInstance (posteriorSigma d) sec := by
      rw [measurable_iff_comap_le, posteriorSigma, MeasurableSpace.comap_comp]
      have hfun : ((fun p : Vec d × Vec d => p.1 + p.2) ∘ sec) = id := by
        funext y
        simp [sec]
      rw [hfun, MeasurableSpace.comap_id]
    let k : Vec d → Vec d := fun y => h (sec y)
    have hk_meas : Measurable k := by
      have hcomp : Measurable (h ∘ sec) := hh_meas.comp hsec_meas
      simpa [k, Function.comp_def] using hcomp
    have hh_factor : ∀ p : Vec d × Vec d, h p = k (s p) := by
      intro p
      let B : Set (Vec d) := {h p}
      have hB : MeasurableSet B := by
        simpa [B] using measurableSet_singleton (h p)
      have hpre : MeasurableSet[posteriorSigma d] (h ⁻¹' B) := hh_meas hB
      have hpre' :
          MeasurableSet[MeasurableSpace.comap s (inferInstance : MeasurableSpace (Vec d))]
            (h ⁻¹' B) := by
        simpa [posteriorSigma] using hpre
      rw [MeasurableSpace.measurableSet_comap] at hpre'
      obtain ⟨A, hA, hAeq⟩ := hpre'
      have hpB : p ∈ h ⁻¹' B := by
        simp [B]
      have hpA : s p ∈ A := by
        have : p ∈ s ⁻¹' A := by
          rw [hAeq]
          exact hpB
        exact this
      have hsecA : sec (s p) ∈ s ⁻¹' A := by
        simpa [hsec_s] using hpA
      have hsec_pre : sec (s p) ∈ h ⁻¹' B := by
        rw [← hAeq]
        exact hsecA
      have hv : h (sec (s p)) ∈ B := hsec_pre
      have heqrec : h (sec (s p)) = h p := by
        simpa [B] using hv
      dsimp [k]
      exact heqrec.symm
    let g : Vec d → Vec d := fun y j => min (max (k y j) (-M)) M
    have hg_bound : ∀ (y : Vec d) (j : Fin d), |g y j| ≤ M := by
      intro y j
      rw [abs_le]
      constructor
      · dsimp [g]
        exact le_min (le_max_right _ _) (by linarith)
      · dsimp [g]
        exact min_le_right _ _
    have hg_meas : Measurable g := by
      rw [measurable_pi_iff]
      intro j
      change Measurable (fun y : Vec d => min (max (k y j) (-M)) M)
      have hkj : Measurable (fun y : Vec d => k y j) :=
        (measurable_pi_iff.mp hk_meas) j
      exact (hkj.max measurable_const).min measurable_const
    have h_ae_eq : ∀ᵐ p ∂μ, h p = g (s p) := by
      filter_upwards [hh_bounded_ae] with p hp
      have hkp : k (s p) = h p := (hh_factor p).symm
      have hgs : g (s p) = h p := by
        funext j
        dsimp [g]
        rw [congr_fun hkp j]
        have hlow : -M ≤ h p j := (abs_le.mp (hp j)).1
        have hup : h p j ≤ M := (abs_le.mp (hp j)).2
        rw [max_eq_left hlow, min_eq_left hup]
      exact hgs.symm
    refine ⟨g, hg_meas, ?_, hg_bound⟩
    filter_upwards [h_ae_eq] with p hp
    simpa [h, μ, s] using hp
  · refine ⟨fun _ _ => 0, measurable_const, ?_, ?_⟩
    · simp only [jointMeasure]
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_neg hPSD]
      simp
    · intro y j
      rw [abs_zero]
      exact hM.le
  /- @proof-region region.target-node.session.4933353a98158cc8 end -/

end Statlib.Imported

