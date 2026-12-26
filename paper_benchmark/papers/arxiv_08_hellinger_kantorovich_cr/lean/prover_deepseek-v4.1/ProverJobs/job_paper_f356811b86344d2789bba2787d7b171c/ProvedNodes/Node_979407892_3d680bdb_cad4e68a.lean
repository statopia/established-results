import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1877328171_2c83c0d3_64b394dd
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2354267983_acf2487f_adc18347
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2902742908_4965869d_ca60b1fc
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_3490004228_57af4b6e_1fd3efc8
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc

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
theorem weighted_pairing_split_integrable_tendsto_3d680bdb : ∀ {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hμ_prob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hμ_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hξv_meas : Measurable
      (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (hsol : SolvesTransportSource lam μ ξ v)
    (hweighted_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2
        + euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) ∂volume < ⊤)
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (hf_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hgradf_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r) ∂volume < ⊤)
    (fR : ℝ → DataSpace m → ℝ)
    (hfR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (fR R))
    (hfdiff_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hgraddiff_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume < ⊤)
    (hfdiff_tendsto : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal)))
    (hgraddiff_tendsto : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal))),
    let h_f : ℝ → ℝ := fun r =>
      if lam = 1 then ∫ x, f x * ξ r x ∂(μ r)
      else if lam = 0 then ∫ x, gradDotField f (v r) x ∂(μ r)
      else (1 - lam) * (∫ x, gradDotField f (v r) x ∂(μ r))
        + lam * (∫ x, f x * ξ r x ∂(μ r))
    let h_R : ℝ → ℝ → ℝ := fun R r =>
      if lam = 1 then ∫ x, fR R x * ξ r x ∂(μ r)
      else if lam = 0 then ∫ x, gradDotField (fR R) (v r) x ∂(μ r)
      else (1 - lam) * (∫ x, gradDotField (fR R) (v r) x ∂(μ r))
        + lam * (∫ x, fR R x * ξ r x ∂(μ r))
    (∀ R : ℝ, 1 ≤ R → IntervalIntegrable (h_R R) volume (0 : ℝ) 1) →
    IntervalIntegrable h_f volume (0 : ℝ) 1 ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        Tendsto (fun R : ℝ => ∫ r in s..t, h_R R r)
          atTop (𝓝 (∫ r in s..t, h_f r)) := by
  /- @proof-region region.target-node.session.cc516d492cea3d74 begin -/
  intro m lam hlam0 hlam1 μ ξ v hμ_prob hμ_ac hξv_meas hsol hweighted_fin
    f hf_lip hf_fin hgradf_fin fR hfR_lip hfdiff_fin hgraddiff_fin
    hfdiff_tendsto hgraddiff_tendsto
  dsimp only
  intro hR_piecewise
  let hfp : ℝ → ℝ := fun r =>
    if lam = 1 then ∫ x, f x * ξ r x ∂(μ r)
    else if lam = 0 then ∫ x, gradDotField f (v r) x ∂(μ r)
    else (1 - lam) * (∫ x, gradDotField f (v r) x ∂(μ r))
      + lam * (∫ x, f x * ξ r x ∂(μ r))
  let hRp : ℝ → ℝ → ℝ := fun R r =>
    if lam = 1 then ∫ x, fR R x * ξ r x ∂(μ r)
    else if lam = 0 then ∫ x, gradDotField (fR R) (v r) x ∂(μ r)
    else (1 - lam) * (∫ x, gradDotField (fR R) (v r) x ∂(μ r))
      + lam * (∫ x, fR R x * ξ r x ∂(μ r))
  change IntervalIntegrable hfp volume (0 : ℝ) 1 ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto (fun R : ℝ => ∫ r in s..t, hRp R r)
        atTop (𝓝 (∫ r in s..t, hfp r))
  have hR_piece : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable (hRp R) volume (0 : ℝ) 1 := by
    simpa only [hRp] using hR_piecewise
  have hmeas_slice := weighted_pairing_slice_measurability_57af4b6e
    lam μ ξ v hμ_prob hμ_ac hξv_meas hsol f hf_lip fR hfR_lip
  rcases hmeas_slice with
    ⟨hAE_xi, hAE_v, hAE_vscaled, hAE_f, hAE_grad, hAE_fdiff, hAE_gdiff⟩
  have normSq_nonneg : ∀ w : DataSpace m, 0 ≤ euclidNormSq w := by
    intro w
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (w a))
  have normSq_smul : ∀ (c : ℝ) (w : DataSpace m),
      euclidNormSq (c • w) = c ^ 2 * euclidNormSq w := by
    intro c w
    unfold euclidNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  have hInt_xi : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r)) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hweighted_fin
    refine lintegral_mono fun r => lintegral_mono fun x => ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (lam * ξ r x), normSq_nonneg ((1 - lam) • v r x)]
  have hInt_v : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hweighted_fin
    refine lintegral_mono fun r => lintegral_mono fun x => ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (lam * ξ r x), normSq_nonneg ((1 - lam) • v r x)]
  have hInt_vscaled : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r)) ∂volume < ⊤ := by
    simpa only [normSq_smul] using hInt_v
  have hsplit := weighted_pairing_split_identities_2c83c0d3
    lam hlam0 hlam1 μ ξ v hμ_prob hμ_ac hξv_meas f hf_lip fR hfR_lip
    hAE_vscaled hInt_vscaled hAE_xi hInt_xi hAE_f hf_fin hAE_grad hgradf_fin
    hAE_fdiff hfdiff_fin hAE_gdiff hgraddiff_fin
  rcases hsplit with ⟨hsplit_f, hsplit_R⟩
  have hξ_meas : Measurable (fun p : ℝ × DataSpace m => ξ p.1 p.2) := by
    simpa only [Function.comp_apply] using measurable_fst.comp hξv_meas
  have hv_meas : Measurable (fun p : ℝ × DataSpace m => v p.1 p.2) := by
    simpa only [Function.comp_apply] using measurable_snd.comp hξv_meas
  have hμ_both : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ r) ∧ μ r ≪ (volume : Measure (DataSpace m)) :=
    fun r hr => ⟨hμ_prob r hr, hμ_ac r hr⟩
  have hR_int := weighted_pairing_combined_integrable_slices_4965869d
    lam hlam0 hlam1 μ ξ v hμ_both hξ_meas hv_meas f hf_lip fR hfR_lip
    hInt_xi hInt_v hf_fin hgradf_fin hfdiff_fin hgraddiff_fin
    hAE_xi hAE_v hAE_f hAE_grad hAE_fdiff hAE_gdiff
  let HR : ℝ → ℝ → ℝ := fun R r =>
    ∫ x, ((1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) ∂(μ r)
  let Hf : ℝ → ℝ := fun r =>
    ∫ x, ((1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) ∂(μ r)
  have hHR_eq_hRp : ∀ R : ℝ, 1 ≤ R →
      HR R =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] hRp R := by
    intro R hR1
    filter_upwards [hsplit_R R hR1] with r hr
    rcases hr with ⟨hmid, h1, h0⟩
    by_cases hone : lam = 1
    · dsimp only [HR, hRp]
      rw [if_pos hone]
      rw [show (fun x : DataSpace m =>
          (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x)
        = (fun x : DataSpace m =>
          (1 - lam) * gradDotField (fR R) (v r) x
            + lam * (fR R x * ξ r x)) by
        funext x; ring]
      exact h1 hone
    · by_cases hzero : lam = 0
      · dsimp only [HR, hRp]
        rw [if_neg hone, if_pos hzero]
        rw [show (fun x : DataSpace m =>
            (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x)
          = (fun x : DataSpace m =>
            (1 - lam) * gradDotField (fR R) (v r) x
              + lam * (fR R x * ξ r x)) by
          funext x; ring]
        exact h0 hzero
      · dsimp only [HR, hRp]
        rw [if_neg hone, if_neg hzero]
        have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hzero)
        have hlt : lam < 1 := lt_of_le_of_ne hlam1 hone
        rcases hmid ⟨hpos, hlt⟩ with ⟨_, _, hint⟩
        rw [show (fun x : DataSpace m =>
            (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x)
          = (fun x : DataSpace m =>
            (1 - lam) * gradDotField (fR R) (v r) x
              + lam * (fR R x * ξ r x)) by
          funext x; ring]
        exact hint
  have hHf_eq_hfp :
      Hf =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] hfp := by
    filter_upwards [hsplit_f] with r hr
    rcases hr with ⟨hmid, h1, h0⟩
    by_cases hone : lam = 1
    · dsimp only [Hf, hfp]
      rw [if_pos hone]
      rw [show (fun x : DataSpace m =>
          (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x)
        = (fun x : DataSpace m =>
          (1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) by
        funext x; ring]
      exact h1 hone
    · by_cases hzero : lam = 0
      · dsimp only [Hf, hfp]
        rw [if_neg hone, if_pos hzero]
        rw [show (fun x : DataSpace m =>
            (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x)
          = (fun x : DataSpace m =>
            (1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) by
          funext x; ring]
        exact h0 hzero
      · dsimp only [Hf, hfp]
        rw [if_neg hone, if_neg hzero]
        have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hzero)
        have hlt : lam < 1 := lt_of_le_of_ne hlam1 hone
        rcases hmid ⟨hpos, hlt⟩ with ⟨_, _, hint⟩
        rw [show (fun x : DataSpace m =>
            (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x)
          = (fun x : DataSpace m =>
            (1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) by
          funext x; ring]
        exact hint
  have hsub01 : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hR_interval_HR : ∀ R : ℝ, 1 ≤ R →
      IntervalIntegrable (HR R) volume (0 : ℝ) 1 := by
    intro R hR1
    refine (hR_piece R hR1).congr_ae ?_
    exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub01
      (hHR_eq_hRp R hR1).symm
  have hcore := weighted_pairing_aebc_core_acf2487f
    lam hlam0 hlam1 μ ξ v hμ_prob hμ_ac hξv_meas f hf_lip fR hfR_lip
    hAE_v hInt_v hAE_xi hInt_xi hAE_f hf_fin hAE_grad hgradf_fin
    hAE_fdiff hfdiff_fin hAE_gdiff hgraddiff_fin hfdiff_tendsto hgraddiff_tendsto
    hR_int hR_interval_HR
  dsimp only at hcore
  rcases hcore with ⟨h_int_f, hAE_Hf, hIntOn_Hf, hHf_int, hL1, hconv_HR⟩
  have hHf_eq_ioc : Hf =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] hfp :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub01 hHf_eq_hfp
  have hHf_piece_int : IntervalIntegrable hfp volume (0 : ℝ) 1 :=
    hHf_int.congr_ae hHf_eq_ioc
  refine ⟨hHf_piece_int, ?_⟩
  intro s t hs hst ht1
  have hsub_st : Set.uIoc s t ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Set.uIoc_of_le hst] at hx
    exact ⟨le_trans hs (le_of_lt hx.1), le_trans hx.2 ht1⟩
  have hR_eq_int : ∀ R : ℝ, 1 ≤ R →
      ∫ r in s..t, hRp R r = ∫ r in s..t, HR R r := by
    intro R hR1
    have hae_restrict : hRp R =ᵐ[volume.restrict (Set.uIoc s t)] HR R :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_st
        (hHR_eq_hRp R hR1).symm
    have hae_vol : ∀ᵐ x ∂volume, x ∈ Set.uIoc s t → hRp R x = HR R x :=
      (MeasureTheory.ae_restrict_iff' (by measurability)).mp hae_restrict
    exact intervalIntegral.integral_congr_ae hae_vol
  have hf_eq_int : ∫ r in s..t, Hf r = ∫ r in s..t, hfp r := by
    have hae_restrict : Hf =ᵐ[volume.restrict (Set.uIoc s t)] hfp :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_st hHf_eq_hfp
    have hae_vol : ∀ᵐ x ∂volume, x ∈ Set.uIoc s t → Hf x = hfp x :=
      (MeasureTheory.ae_restrict_iff' (by measurability)).mp hae_restrict
    exact intervalIntegral.integral_congr_ae hae_vol
  have hconv_HR' : Tendsto (fun R : ℝ => ∫ r in s..t, HR R r)
      atTop (𝓝 (∫ r in s..t, hfp r)) := by
    simpa only [HR, Hf, hf_eq_int] using hconv_HR s t hs hst ht1
  have hfun_eq : (fun R : ℝ => ∫ r in s..t, HR R r)
      =ᶠ[atTop] (fun R : ℝ => ∫ r in s..t, hRp R r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    exact (hR_eq_int R hR1).symm
  exact Filter.Tendsto.congr' hfun_eq hconv_HR'
  /- @proof-region region.target-node.session.cc516d492cea3d74 end -/

end Statlib.Imported

