import Lean
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Vocabulary
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.ProvedNodes
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Base

namespace PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

theorem paper_60816a0e092e4629ad52d77e8fde58da
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : iIndepFun (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      IdentDistrib (upperTriX ε p) (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex,
      MemLp (upperTriX ε p) (4 : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex,
      ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = σ ^ 2) :
    ∃ L0 : ℕ,
      (∀ L : ℕ, L0 ≤ L → 0 < sL μ ε L) ∧
      (∀ L : ℕ, L0 ≤ L →
        iIndepFun (fun p : UpperTriIndex => upperTriX (truncatedArray μ ε σ L) p) μ ∧
        (∀ p : UpperTriIndex,
          IdentDistrib (upperTriX (truncatedArray μ ε σ L) p)
            (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩) μ μ) ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ (p : UpperTriIndex) (ω : Ω),
          |upperTriX (truncatedArray μ ε σ L) p ω| ≤ B) ∧
        (∀ p : UpperTriIndex,
          ∫ ω, upperTriX (truncatedArray μ ε σ L) p ω ∂μ = 0) ∧
        (∀ p : UpperTriIndex,
          ∫ ω, (upperTriX (truncatedArray μ ε σ L) p ω) ^ 2 ∂μ = σ ^ 2)) ∧
      Tendsto (fun L : ℕ => tauL μ ε σ L) atTop (𝓝 (0 : ℝ)) ∧
      ∀ᵐ ω ∂μ, ∀ L : ℕ, L0 ≤ L →
        Tendsto
          (fun n : ℕ =>
            matrixSpectralNorm
              (hermitianNoiseMatrix ε n ω -
                hermitianNoiseMatrix (truncatedArray μ ε σ L) n ω))
          atTop (𝓝 (2 * tauL μ ε σ L))
:= by
  /- @proof-region region.root.93c2ba368e7e begin -/
  obtain ⟨L0, hpos, htau⟩ :=
    truncation_eventual_positivity_and_tau_3e508c4a σ hσ ε hε_meas hε_memLp hε_mean hε_second
  refine ⟨L0, hpos, ?_, htau, ?_⟩
  · intro L hL
    have hspos : 0 < sL μ ε L := hpos L hL
    let G : ℝ → ℝ := fun x => epsScaled μ ε σ L x
    have htrunc_meas : Measurable (truncBasis L) := by
      unfold truncBasis
      refine Measurable.ite ?_ measurable_id measurable_const
      exact measurableSet_le continuous_abs.measurable measurable_const
    have hhat_meas : Measurable (epsHat μ ε L) := by
      unfold epsHat
      exact htrunc_meas.sub measurable_const
    have hG_meas : Measurable G := by
      show Measurable (epsScaled μ ε σ L)
      unfold epsScaled
      exact measurable_const.mul hhat_meas
    have hindep :
        iIndepFun (fun p : UpperTriIndex =>
          upperTriX (truncatedArray μ ε σ L) p) μ := by
      have h := hε_indep.comp (fun _ : UpperTriIndex => G) (fun _ => hG_meas)
      simpa [Function.comp_def, upperTriX, truncatedArray, G] using h
    have hident : ∀ p : UpperTriIndex,
        IdentDistrib (upperTriX (truncatedArray μ ε σ L) p)
          (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩) μ μ := by
      intro p
      have h := (hε_ident p).comp hG_meas
      simpa [Function.comp_def, upperTriX, truncatedArray, G] using h
    have htruncBound : ∀ x : ℝ, |truncBasis L x| ≤ (L : ℝ) := by
      intro x
      unfold truncBasis
      split_ifs with hx
      · exact hx
      · simp
    have hmeanBound : |truncMean μ ε L| ≤ (L : ℝ) := by
      unfold truncMean
      have h1 :
          |∫ ω, truncBasis L (ε 0 1 ω) ∂μ| ≤
            ∫ ω, |truncBasis L (ε 0 1 ω)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (MeasureTheory.norm_integral_le_integral_norm (μ := μ)
            (fun ω : Ω => truncBasis L (ε 0 1 ω)))
      refine le_trans h1 ?_
      have h2 :
          (∫ ω, |truncBasis L (ε 0 1 ω)| ∂μ) ≤
            ∫ _ : Ω, (L : ℝ) ∂μ := by
        refine MeasureTheory.integral_mono_of_nonneg
          (μ := μ) (f := fun ω : Ω => |truncBasis L (ε 0 1 ω)|)
          (g := fun _ : Ω => (L : ℝ)) ?_ (integrable_const _) ?_
        · exact Filter.Eventually.of_forall (fun ω => abs_nonneg _)
        · exact Filter.Eventually.of_forall (fun ω => htruncBound _)
      refine le_trans h2 ?_
      simp
    have hhatBound : ∀ x : ℝ, |epsHat μ ε L x| ≤ 2 * (L : ℝ) := by
      intro x
      unfold epsHat
      calc
        |truncBasis L x - truncMean μ ε L|
            ≤ |truncBasis L x| + |truncMean μ ε L| := abs_sub _ _
        _ ≤ (L : ℝ) + (L : ℝ) := add_le_add (htruncBound x) hmeanBound
        _ = 2 * (L : ℝ) := by ring
    have hG_bound : ∀ x : ℝ,
        |G x| ≤ |σ / sL μ ε L| * (2 * (L : ℝ)) := by
      intro x
      show |(σ / sL μ ε L) * epsHat μ ε L x| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hhatBound x) (abs_nonneg _)
    have hbounded : ∃ B : ℝ, 0 ≤ B ∧
        ∀ (p : UpperTriIndex) (ω : Ω),
          |upperTriX (truncatedArray μ ε σ L) p ω| ≤ B := by
      refine ⟨|σ / sL μ ε L| * (2 * (L : ℝ)),
        mul_nonneg (abs_nonneg _) (by positivity), ?_⟩
      intro p ω
      have hcoord :
          upperTriX (truncatedArray μ ε σ L) p ω = G (upperTriX ε p ω) := rfl
      rw [hcoord]
      exact hG_bound (upperTriX ε p ω)
    have htrunc_p_meas : ∀ p : UpperTriIndex,
        Measurable (fun ω : Ω => truncBasis L (upperTriX ε p ω)) := by
      intro p
      exact htrunc_meas.comp (hε_meas p)
    have htrunc_p_int : ∀ p : UpperTriIndex,
        Integrable (fun ω : Ω => truncBasis L (upperTriX ε p ω)) μ := by
      intro p
      refine MeasureTheory.Integrable.of_bound (htrunc_p_meas p).aestronglyMeasurable
        (L : ℝ) ?_
      exact Filter.Eventually.of_forall (fun ω => by
        simpa only [Real.norm_eq_abs] using htruncBound (upperTriX ε p ω))
    have hmean_const : (∫ ω : Ω, truncMean μ ε L ∂μ) = truncMean μ ε L := by
      rw [MeasureTheory.integral_const]
      simp
    have hepsHat_zero : ∀ p : UpperTriIndex,
        ∫ ω, epsHat μ ε L (upperTriX ε p ω) ∂μ = 0 := by
      intro p
      have hdistInt :
          (∫ ω, truncBasis L (upperTriX ε p ω) ∂μ) = truncMean μ ε L := by
        have h := ((hε_ident p).comp htrunc_meas).integral_eq
        simpa [Function.comp_def, upperTriX, truncMean] using h
      unfold epsHat
      rw [MeasureTheory.integral_sub (htrunc_p_int p) (integrable_const _)]
      rw [hdistInt, hmean_const, sub_self]
    have hmean_zero : ∀ p : UpperTriIndex,
        ∫ ω, upperTriX (truncatedArray μ ε σ L) p ω ∂μ = 0 := by
      intro p
      have hcoord :
          (fun ω => upperTriX (truncatedArray μ ε σ L) p ω) =
            fun ω => epsScaled μ ε σ L (upperTriX ε p ω) := rfl
      rw [hcoord]
      calc
        (∫ ω, epsScaled μ ε σ L (upperTriX ε p ω) ∂μ)
            = (σ / sL μ ε L) *
                ∫ ω, epsHat μ ε L (upperTriX ε p ω) ∂μ := by
              unfold epsScaled
              exact MeasureTheory.integral_const_mul _ _
        _ = 0 := by rw [hepsHat_zero p, mul_zero]
    have hhat_sq_meas : Measurable (fun x : ℝ => (epsHat μ ε L x) ^ 2) := by
      simpa only [pow_two] using hhat_meas.mul hhat_meas
    have hsLsq_nonneg : 0 ≤ sLsquared μ ε L := by
      unfold sLsquared
      exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)
    have hsL_sq : (sL μ ε L) ^ 2 = sLsquared μ ε L :=
      Real.sq_sqrt hsLsq_nonneg
    have hsecond_zero : ∀ p : UpperTriIndex,
        ∫ ω, (upperTriX (truncatedArray μ ε σ L) p ω) ^ 2 ∂μ = σ ^ 2 := by
      intro p
      change (∫ ω, (epsScaled μ ε σ L (upperTriX ε p ω)) ^ 2 ∂μ) = σ ^ 2
      have hsqInt :
          ∫ ω, (epsHat μ ε L (upperTriX ε p ω)) ^ 2 ∂μ =
            sLsquared μ ε L := by
        have h := ((hε_ident p).comp hhat_sq_meas).integral_eq
        simpa [Function.comp_def, upperTriX, sLsquared] using h
      calc
        (∫ ω, (epsScaled μ ε σ L (upperTriX ε p ω)) ^ 2 ∂μ)
            = ∫ ω, (σ / sL μ ε L) ^ 2 *
                (epsHat μ ε L (upperTriX ε p ω)) ^ 2 ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall ?_)
              intro ω
              dsimp only
              rw [epsScaled, mul_pow]
        _ = (σ / sL μ ε L) ^ 2 *
              (∫ ω, (epsHat μ ε L (upperTriX ε p ω)) ^ 2 ∂μ) := by
              exact MeasureTheory.integral_const_mul _ _
        _ = (σ / sL μ ε L) ^ 2 * sLsquared μ ε L := by rw [hsqInt]
        _ = σ ^ 2 := by
              rw [← hsL_sq]
              have hsL_ne : sL μ ε L ≠ 0 := ne_of_gt hspos
              field_simp [hsL_ne]
    exact ⟨hindep, hident, hbounded, hmean_zero, hsecond_zero⟩
  · have hev : ∀ᵐ ω ∂μ, ∀ (L : {L : ℕ // L0 ≤ L}),
        Tendsto
          (fun n : ℕ =>
            matrixSpectralNorm
              (hermitianNoiseMatrix ε n ω -
                hermitianNoiseMatrix (truncatedArray μ ε σ L.1) n ω))
          atTop (𝓝 (2 * tauL μ ε σ L.1)) := by
      rw [MeasureTheory.ae_all_iff]
      intro L
      exact fixed_cutoff_spectral_limit_cea8d89d σ hσ ε hε_meas hε_indep hε_ident
        hε_memLp hε_mean L.1 (hpos L.1 L.2)
    exact hev.mono (fun ω hω L hL => hω ⟨L, hL⟩)
  /- @proof-region region.root.93c2ba368e7e end -/

end Statlib.Imported

