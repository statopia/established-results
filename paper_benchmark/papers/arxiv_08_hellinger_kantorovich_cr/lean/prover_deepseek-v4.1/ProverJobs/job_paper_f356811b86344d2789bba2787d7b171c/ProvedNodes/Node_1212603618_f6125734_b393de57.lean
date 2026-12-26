import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_3909787779_a3239562_75452e1b

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem weighted_slope_l1_convergence_f6125734 : ∀ (m : ℕ) (hm : 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1, μ r ≪ (volume : Measure (DataSpace m)))
    (ξ : ℝ × DataSpace m → ℝ)
    (v : ℝ × DataSpace m → DataSpace m)
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p, v p)))
    (hE_meas : AEMeasurable
      (fun r : ℝ => ∫⁻ x : DataSpace m,
        ENNReal.ofReal ((lam * ξ (r, x)) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v (r, x)))
          ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (henergy : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x : DataSpace m,
        ENNReal.ofReal ((lam * ξ (r, x)) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v (r, x)))
          ∂(μ r)) ∂volume < ⊤)
    (g : DataSpace m → ℝ) (hg : Continuous g)
    (N0 : ℕ) (hN0 : 1 ≤ N0)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (gn : ℕ → DataSpace m → ℝ)
    (hgn_smooth : ∀ n, N0 ≤ n → SmoothCompactSupport (gn n))
    (hgn_close : ∀ n : ℕ, 0 < n → N0 ≤ n → ∀ x : DataSpace m,
      |gn n x - g x| ≤ C / (n : ℝ))
    (hgn_grad : ∀ n, N0 ≤ n → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (gn n) x)) ≤ L)
    (hg_grad : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L)
    (hgn_grad_conv : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Tendsto (fun n : ℕ => gradVec (gn n) x) atTop (𝓝 (gradVec g x)))
    (hH_int : ∀ n, N0 ≤ n →
      IntervalIntegrable
        (fun r : ℝ =>
          (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (fun y => v (r, y)) x ∂(μ r)) +
            lam * (∫ x : DataSpace m, gn n x * ξ (r, x) ∂(μ r)))
        volume (0 : ℝ) 1),
    IntervalIntegrable
      (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace m, gradDotField g (fun y => v (r, y)) x ∂(μ r)) +
          lam * (∫ x : DataSpace m, g x * ξ (r, x) ∂(μ r)))
      volume (0 : ℝ) 1 ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto
        (fun n : ℕ => ∫ r in s..t,
          (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (fun y => v (r, y)) x ∂(μ r)) +
            lam * (∫ x : DataSpace m, gn n x * ξ (r, x) ∂(μ r)))
        atTop
        (𝓝 (∫ r in s..t,
          (1 - lam) * (∫ x : DataSpace m, gradDotField g (fun y => v (r, y)) x ∂(μ r)) +
            lam * (∫ x : DataSpace m, g x * ξ (r, x) ∂(μ r)))) := by
  /- @proof-region region.target-node.session.c1be21fac7f3d7b8 begin -/
  intro m hm lam hlam0 hlam1 μ hprob hmu_ac ξ v hmeas hE_meas henergy
    g hg N0 hN0 C L hC hL gn hgn_smooth hgn_close hgn_grad hg_grad hgn_grad_conv hH_int
  let ρ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let ξc : ℝ → DataSpace m → ℝ := fun r x => ξ (r, x)
  let vc : ℝ → DataSpace m → DataSpace m := fun r y => v (r, y)
  let E : ℝ → ENNReal := fun r =>
    ∫⁻ x : DataSpace m,
      ENNReal.ofReal ((lam * ξ (r, x)) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v (r, x)))
      ∂(μ r)
  let Hseq : ℕ → ℝ → ℝ := fun n r =>
    (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (fun y => v (r, y)) x ∂(μ r)) +
      lam * (∫ x : DataSpace m, gn n x * ξ (r, x) ∂(μ r))
  let Hlim : ℝ → ℝ := fun r =>
    (1 - lam) * (∫ x : DataSpace m, gradDotField g (fun y => v (r, y)) x ∂(μ r)) +
      lam * (∫ x : DataSpace m, g x * ξ (r, x) ∂(μ r))
  have hμ_prob_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ r) ∧ μ r ≪ (volume : Measure (DataSpace m)) :=
    fun r hr => ⟨hprob r hr, hmu_ac r hr⟩
  have hξ_meas : Measurable (fun p : ℝ × DataSpace m => ξc p.1 p.2) := by
    simpa only [ξc] using measurable_fst.comp hmeas
  have hv_meas : Measurable (fun p : ℝ × DataSpace m => vc p.1 p.2) := by
    simpa only [vc] using measurable_snd.comp hmeas
  have hchild := weighted_slope_slice_bound_and_sqrt_energy_a3239562
    (m := m) hm lam hlam0 hlam1 μ hμ_prob_ac ξc vc hξ_meas hv_meas
    hE_meas henergy g hg N0 hN0 C hC L hL gn hgn_smooth hgn_close
    hgn_grad hg_grad hgn_grad_conv
  rcases hchild with ⟨hE_sqrt_int, hE_good⟩
  have hAE_tendsto : ∀ᵐ r ∂ρ,
      Tendsto (fun n : ℕ => Hseq n r) atTop (𝓝 (Hlim r)) := by
    filter_upwards [hE_good] with r hr
    simpa [Hseq, Hlim] using hr.2.2.2.1
  have hHseq_intOn : ∀ n : ℕ, N0 ≤ n →
      IntegrableOn (Hseq n) (Set.Icc (0 : ℝ) 1) volume := by
    intro n hn
    have h : IntervalIntegrable (Hseq n) volume (0 : ℝ) 1 := by
      simpa [Hseq] using hH_int n hn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h
  have hHseq_ae_strong : ∀ n : ℕ, N0 ≤ n → AEStronglyMeasurable (Hseq n) ρ := by
    intro n hn
    exact (hHseq_intOn n hn).aestronglyMeasurable
  have hHsubseq_ae_strong : ∀ k : ℕ,
      AEStronglyMeasurable (fun r : ℝ => Hseq (k + N0) r) ρ := by
    intro k
    exact hHseq_ae_strong (k + N0) (Nat.le_add_left N0 k)
  have hHsubseq_eventually_limit : ∀ᵐ r ∂ρ,
      ∃ l : ℝ, Tendsto (fun k : ℕ => Hseq (k + N0) r) atTop (𝓝 l) := by
    filter_upwards [hAE_tendsto] with r hr
    exact ⟨Hlim r, (Filter.tendsto_add_atTop_iff_nat N0).mpr hr⟩
  obtain ⟨f_lim, hf_strong, hf_tendsto⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae hHsubseq_ae_strong
      hHsubseq_eventually_limit
  have hf_eq_Hlim : (fun r : ℝ => f_lim r) =ᵐ[ρ] Hlim := by
    have hsub_tendsto : ∀ᵐ r ∂ρ,
        Tendsto (fun k : ℕ => Hseq (k + N0) r) atTop (𝓝 (Hlim r)) := by
      filter_upwards [hAE_tendsto] with r hr
      exact (Filter.tendsto_add_atTop_iff_nat N0).mpr hr
    filter_upwards [hf_tendsto, hsub_tendsto] with r hr1 hr2
    exact tendsto_nhds_unique hr1 hr2
  have hHlim_ae_strong : AEStronglyMeasurable Hlim ρ :=
    (hf_strong.aestronglyMeasurable).congr hf_eq_Hlim
  have hK_nonneg : 0 ≤ 2 * L + C / (N0 : ℝ) := by
    have hN0real : (1 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0
    have hdiv : 0 ≤ C / (N0 : ℝ) := div_nonneg hC (by linarith)
    linarith
  have hbound_int : Integrable (fun r : ℝ =>
      (2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal) ρ :=
    hE_sqrt_int.const_mul _
  have hdiff_raw_ae_strong_shift : ∀ k : ℕ,
      AEStronglyMeasurable (fun r : ℝ => Hseq (k + N0) r - Hlim r) ρ := by
    intro k
    exact (hHseq_ae_strong (k + N0) (Nat.le_add_left N0 k)).sub hHlim_ae_strong
  have hdiff_ae_strong_shift : ∀ k : ℕ,
      AEStronglyMeasurable (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖) ρ :=
    fun k => (hdiff_raw_ae_strong_shift k).norm
  have hdiff_bound : ∀ k : ℕ, ∀ᵐ r ∂ρ,
      ‖Hseq (k + N0) r - Hlim r‖ ≤
        (2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal := by
    intro k
    filter_upwards [hE_good] with r hr
    have h := hr.2.2.2.2 (k + N0) (Nat.le_add_left N0 k)
    simpa [Hseq, Hlim, Real.norm_eq_abs] using h
  have hdiff_norm_bound : ∀ k : ℕ, ∀ᵐ r ∂ρ,
      ‖‖Hseq (k + N0) r - Hlim r‖‖ ≤
        (2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal := by
    intro k
    filter_upwards [hdiff_bound k] with r hr
    simpa [Real.norm_eq_abs, abs_abs] using hr
  have hdiff_tendsto_zero : ∀ᵐ r ∂ρ,
      Tendsto (fun k : ℕ => ‖Hseq (k + N0) r - Hlim r‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hAE_tendsto] with r hr
    have hsub : Tendsto (fun k : ℕ => Hseq (k + N0) r) atTop (𝓝 (Hlim r)) :=
      (Filter.tendsto_add_atTop_iff_nat N0).mpr hr
    simpa using (hsub.sub_const (Hlim r)).norm
  have hL1_shift : Tendsto (fun k : ℕ =>
      ∫ r : ℝ, ‖Hseq (k + N0) r - Hlim r‖ ∂ρ) atTop (𝓝 (0 : ℝ)) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun r : ℝ => (2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal)
      hdiff_ae_strong_shift hbound_int hdiff_norm_bound hdiff_tendsto_zero
    simpa using h
  have hdiff_N0_int : Integrable (fun r : ℝ => Hseq N0 r - Hlim r) ρ := by
    have hstrong : AEStronglyMeasurable (fun r : ℝ => Hseq N0 r - Hlim r) ρ := by
      simpa using hdiff_raw_ae_strong_shift 0
    have hbound : ∀ᵐ r ∂ρ, ‖Hseq N0 r - Hlim r‖ ≤
        ‖(2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal‖ := by
      filter_upwards [hdiff_bound 0] with r hr
      have hR : ‖(2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal‖ =
          (2 * L + C / (N0 : ℝ)) * Real.sqrt (E r).toReal := by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hK_nonneg (Real.sqrt_nonneg _))]
      rw [hR]
      simpa using hr
    exact hbound_int.mono hstrong hbound
  have hHlim_int : Integrable Hlim ρ := by
    have hN0_int : Integrable (Hseq N0) ρ := hHseq_intOn N0 le_rfl
    have htmp := hN0_int.sub hdiff_N0_int
    convert htmp using 1
    funext r
    change Hlim r = Hseq N0 r - (Hseq N0 r - Hlim r)
    ring
  have hHlim_interval : IntervalIntegrable Hlim volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hHlim_int
  refine ⟨hHlim_interval, ?_⟩
  · intro s t hs hst ht
    change Tendsto (fun n : ℕ => ∫ r in s..t, Hseq n r) atTop
      (𝓝 (∫ r in s..t, Hlim r))
    have hsubset_Icc : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := by
      intro r hr
      exact ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
    have hsubset_uIoc : Set.uIoc s t ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le hst]
      intro r hr
      exact ⟨le_trans hs (le_of_lt hr.1), le_trans hr.2 ht⟩
    have hseq_shift_int : ∀ k : ℕ, Integrable (fun r : ℝ => Hseq (k + N0) r) ρ := by
      intro k
      exact hHseq_intOn (k + N0) (Nat.le_add_left N0 k)
    have hdiff_shift_int : ∀ k : ℕ,
        Integrable (fun r : ℝ => Hseq (k + N0) r - Hlim r) ρ := by
      intro k
      exact (hseq_shift_int k).sub hHlim_int
    have hdiff_norm_shift_int : ∀ k : ℕ,
        Integrable (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖) ρ := by
      intro k
      exact (hdiff_shift_int k).norm
    have hnorm_le_full : ∀ k : ℕ,
        ‖(∫ r in s..t, Hseq (k + N0) r) - ∫ r in s..t, Hlim r‖ ≤
          ∫ r : ℝ, ‖Hseq (k + N0) r - Hlim r‖ ∂ρ := by
      intro k
      have hseq_on_Icc : IntegrableOn (fun r : ℝ => Hseq (k + N0) r)
          (Set.Icc s t) volume :=
        (show IntegrableOn (fun r : ℝ => Hseq (k + N0) r)
            (Set.Icc (0 : ℝ) 1) volume from hseq_shift_int k).mono_set hsubset_Icc
      have hHlim_on_Icc : IntegrableOn Hlim (Set.Icc s t) volume :=
        (show IntegrableOn Hlim (Set.Icc (0 : ℝ) 1) volume from hHlim_int).mono_set hsubset_Icc
      have hdiff_on_Icc : IntegrableOn (fun r : ℝ => Hseq (k + N0) r - Hlim r)
          (Set.Icc s t) volume :=
        (show IntegrableOn (fun r : ℝ => Hseq (k + N0) r - Hlim r)
            (Set.Icc (0 : ℝ) 1) volume from hdiff_shift_int k).mono_set hsubset_Icc
      have hnorm_on_Icc : IntegrableOn (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖)
          (Set.Icc s t) volume :=
        (show IntegrableOn (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖)
            (Set.Icc (0 : ℝ) 1) volume from hdiff_norm_shift_int k).mono_set hsubset_Icc
      have hseq_interval : IntervalIntegrable (fun r : ℝ => Hseq (k + N0) r) volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hseq_on_Icc
      have hHlim_interval_st : IntervalIntegrable Hlim volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hHlim_on_Icc
      have hdiff_interval : IntervalIntegrable
          (fun r : ℝ => Hseq (k + N0) r - Hlim r) volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hdiff_on_Icc
      have hnorm_interval : IntervalIntegrable
          (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖) volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hnorm_on_Icc
      have hlin : (∫ r in s..t, Hseq (k + N0) r) - ∫ r in s..t, Hlim r =
          ∫ r in s..t, (Hseq (k + N0) r - Hlim r) := by
        exact (intervalIntegral.integral_sub hseq_interval hHlim_interval_st).symm
      have hnorm_interval_le :
          ‖∫ r in s..t, (Hseq (k + N0) r - Hlim r)‖ ≤
            ∫ r in s..t, ‖Hseq (k + N0) r - Hlim r‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hst
          (Filter.Eventually.of_forall (fun _ _ => le_rfl)) hnorm_interval
      have hint_eq_uIoc :
          (∫ r in s..t, ‖Hseq (k + N0) r - Hlim r‖) =
            ∫ r in Set.uIoc s t, ‖Hseq (k + N0) r - Hlim r‖ ∂volume := by
        rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
        simp [hst]
      have hmono_set :
          (∫ r in Set.uIoc s t, ‖Hseq (k + N0) r - Hlim r‖ ∂volume) ≤
            ∫ r in Set.Icc (0 : ℝ) 1, ‖Hseq (k + N0) r - Hlim r‖ ∂volume := by
        apply MeasureTheory.setIntegral_mono_set
        · exact (show IntegrableOn (fun r : ℝ => ‖Hseq (k + N0) r - Hlim r‖)
              (Set.Icc (0 : ℝ) 1) volume from hdiff_norm_shift_int k)
        · refine Filter.Eventually.of_forall ?_
          intro r
          exact norm_nonneg _
        · refine Filter.Eventually.of_forall ?_
          intro r hr
          exact hsubset_uIoc hr
      calc
        ‖(∫ r in s..t, Hseq (k + N0) r) - ∫ r in s..t, Hlim r‖
            = ‖∫ r in s..t, (Hseq (k + N0) r - Hlim r)‖ := by rw [hlin]
        _ ≤ ∫ r in s..t, ‖Hseq (k + N0) r - Hlim r‖ := hnorm_interval_le
        _ = ∫ r in Set.uIoc s t, ‖Hseq (k + N0) r - Hlim r‖ ∂volume := hint_eq_uIoc
        _ ≤ ∫ r in Set.Icc (0 : ℝ) 1, ‖Hseq (k + N0) r - Hlim r‖ ∂volume := hmono_set
        _ = ∫ r : ℝ, ‖Hseq (k + N0) r - Hlim r‖ ∂ρ := rfl
    have hu_zero : Tendsto (fun k : ℕ =>
        (∫ r in s..t, Hseq (k + N0) r) - ∫ r in s..t, Hlim r)
        atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero_norm hnorm_le_full hL1_shift
    have hshift : Tendsto (fun k : ℕ => ∫ r in s..t, Hseq (k + N0) r)
        atTop (𝓝 (∫ r in s..t, Hlim r)) := by
      have h := hu_zero.add_const (∫ r in s..t, Hlim r)
      simpa using h
    exact (Filter.tendsto_add_atTop_iff_nat N0).mp hshift
  /- @proof-region region.target-node.session.c1be21fac7f3d7b8 end -/

end Statlib.Imported

