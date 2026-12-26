import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ExternalNodes.Node_44507bba082747f693f1
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ExternalNodes.Node_f4a0306df612439790bc
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem Theorem_1
    (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (eta : ℝ) (heta_nonneg : 0 ≤ eta) (heta_lt : eta < 1)
    (tau : ℕ → ℝ)
    (htau_pos : ∀ n : ℕ, 1 ≤ n → 0 < tau n)
    (htau_lower : ∀ n : ℕ, 1 ≤ n → 2 * sigma * Real.sqrt (Real.log (n : ℝ)) ≤ tau n)
    (eps : ℕ → ℝ)
    (heps_pos : ∀ n : ℕ, 1 ≤ n → 0 < eps n)
    (heps_tendsto : Tendsto eps atTop (𝓝 0))
    (heps_scale : Tendsto (fun n : ℕ => (n : ℝ) * (eps n) ^ 2) atTop atTop)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (hprior : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) ≤
        prior {f : ↥F | supNorm (fun x => (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x)
          ≤ ENNReal.ofReal (eps n)})
    (m : ℕ → ℕ)
    (hm : ∀ n : ℕ, 1 ≤ n → (m n : ℝ) / (n : ℝ) ≤ eta) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (ΩU : Type*) [MeasurableSpace ΩU] (nu : Measure ΩU) [IsProbabilityMeasure nu],
        Tendsto
          (fun n : ℕ =>
            (⨆ T : Adversary d n (m n) ΩU,
              ∫⁻ data, generalizedPosterior (n := n) F prior lam (tau n) sigma data
                {f : ↥F |
                  M / (1 - lam) *
                      (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2)
                    ≤ renyiDivergence lam
                        (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
                        (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)}
                ∂ (contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
                      nu T.1)).toReal)
          atTop (𝓝 0)
:= by
  /- @proof-region region.root.2822cfc2797e begin -/
  classical
  let A0 : ℝ := (1 + 2 * lam) / sigma ^ 2
  let A1 : ℝ := 1 + lam * (1 + lam) / sigma ^ 2
  have hsig2 : 0 < sigma ^ 2 := by positivity
  have hA0_pos : 0 < A0 := by
    dsimp [A0]
    exact div_pos (by linarith) hsig2
  have hA1_pos : 0 < A1 := by
    dsimp [A1]
    have hnum : 0 < lam * (1 + lam) := by nlinarith
    have hdiv : 0 < lam * (1 + lam) / sigma ^ 2 := div_pos hnum hsig2
    linarith
  have h1eta : 0 < 1 - eta := by linarith [heta_lt]
  let cM : ℝ := max A0 A1 + 1
  let M : ℝ := cM / (1 - eta)
  have hcM_pos : 0 < cM := by
    dsimp [cM]
    have hle : A0 ≤ max A0 A1 := le_max_left _ _
    linarith
  have hM_pos : 0 < M := div_pos hcM_pos h1eta
  have hM_eq : (1 - eta) * M = cM := by
    dsimp [M]
    field_simp [h1eta.ne']
  have hA0_le : A0 + 1 ≤ (1 - eta) * M := by
    rw [hM_eq]
    dsimp [cM]
    linarith [le_max_left A0 A1]
  have hA1_le : A1 + 1 ≤ (1 - eta) * M := by
    rw [hM_eq]
    dsimp [cM]
    linarith [le_max_right A0 A1]
  refine ⟨M, hM_pos, ?_⟩
  intro ΩU _ nu _
  have hw_nonneg : ∀ (n : ℕ) (y : ℝ), 0 ≤ thresholdWeight lam (tau n) y := by
    intro n y
    unfold thresholdWeight
    exact div_nonneg (le_of_lt hlam_pos) (le_trans (by norm_num) (le_max_left _ _))
  have hw_le : ∀ (n : ℕ) (y : ℝ), thresholdWeight lam (tau n) y ≤ lam := by
    intro n y
    unfold thresholdWeight
    have hden : (1 : ℝ) ≤ max (1 : ℝ) ((y / tau n) ^ 2) := le_max_left _ _
    have hdpos : (0 : ℝ) < max (1 : ℝ) ((y / tau n) ^ 2) := lt_of_lt_of_le zero_lt_one hden
    rw [div_le_iff₀ hdpos]
    nlinarith [hlam_pos, hden]
  have hw_moment : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℝ, y ^ 2 * thresholdWeight lam (tau n) y ≤ lam * (tau n) ^ 2 := by
    intro n hn y
    have htpos : 0 < tau n := htau_pos n hn
    have htne : tau n ≠ 0 := ne_of_gt htpos
    unfold thresholdWeight
    have hline : (y / tau n) ^ 2 * (tau n) ^ 2 = y ^ 2 := by
      field_simp [htne]
    have hdpos : (0 : ℝ) < max (1 : ℝ) ((y / tau n) ^ 2) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← mul_div_assoc, div_le_iff₀ hdpos]
    have hz_le_d : (y / tau n) ^ 2 ≤ max (1 : ℝ) ((y / tau n) ^ 2) := le_max_right _ _
    calc y ^ 2 * lam = ((y / tau n) ^ 2 * (tau n) ^ 2) * lam := by rw [hline]
      _ = ((y / tau n) ^ 2 * lam) * (tau n) ^ 2 := by ring
      _ ≤ (max (1 : ℝ) ((y / tau n) ^ 2) * lam) * (tau n) ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hz_le_d (le_of_lt hlam_pos)) (sq_nonneg _)
      _ = lam * tau n ^ 2 * max (1 : ℝ) ((y / tau n) ^ 2) := by ring
  let xi : (n : ℕ) → Fin n → SampleSpace d n → ℝ := fun n i data =>
    ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1) / sigma
  let Fn : (n : ℕ) → Set ↥F := fun n =>
    {f : ↥F | supNorm (fun x : Fin d → ℝ =>
      (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal (eps n)}
  let Bset : (n : ℕ) → Set (SampleSpace d n) := fun n =>
    {data | ∀ i : Fin n, |xi n i data| ≤ Real.sqrt (3 * Real.log (n : ℝ))}
  let Cset : (n : ℕ) → Set (SampleSpace d n) := fun n =>
    {data | ENNReal.ofReal (Real.exp
      ((-2 * (m n : ℝ) * Real.log (n : ℝ)) -
        (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) ≤
      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum
        F prior f0 sigma lam data (m n)
        (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 (eps n))}
  let Aset : (n : ℕ) → Set (SampleSpace d n) := fun n => Bset n ∩ Cset n
  let Bad : (n : ℕ) → Set ↥F := fun n =>
    {f : ↥F | M / (1 - lam) * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2) ≤
      renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
        (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)}
  let Iweight : (n : ℕ) → Finset (Fin n) → SampleSpace d n → Set ↥F → ENNReal :=
    fun n J data B =>
      ∫⁻ f, ENNReal.ofReal (Real.exp (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i ∈ J, thresholdWeight lam (tau n) ((data i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))))
        ∂(prior.restrict B)
  let Ilambda : (n : ℕ) → Finset (Fin n) → SampleSpace d n → Set ↥F → ENNReal :=
    fun n J data B =>
      ∫⁻ f, ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ J,
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))))
        ∂(prior.restrict B)
  have hsup_eq : ∀ c : ℝ,
      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 c =
        {f : ↥F | supNorm (fun x : Fin d → ℝ =>
          (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal c} := by
    intro c
    rfl
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := by
    intro n
    have hren := (renyi_divergence_measurable_cb11c440 d P_X sigma hsigma F hF f0 lam hlam_pos hlam_lt).2
    simpa [Bad] using (measurableSet_le (measurable_const (a := M / (1 - lam) * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2))) hren)
  have hFn_meas : ∀ n : ℕ, MeasurableSet (Fn n) := by
    intro n
    have h := (posterior_events_measurable_0538c9bb d n P_X sigma hsigma F (fun f hf => (hF f hf).1)
      prior f0 lam hlam_pos hlam_lt (m n) (eps n)
      (Real.exp ((-2 * (m n : ℝ) * Real.log (n : ℝ)) -
        (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2))).1
    simpa [Fn, hsup_eq] using h
  have hB_meas : ∀ n : ℕ, 1 ≤ n → MeasurableSet (Bset n) := by
    intro n hn
    have hξ := sample_coordinates_iid_gaussian_e791809a d P_X sigma hsigma F hF f0 n hn
    obtain ⟨hmeasi, -, -⟩ := hξ
    have hset : Bset n = ⋂ i : Fin n, {data : SampleSpace d n | |xi n i data| ≤ Real.sqrt (3 * Real.log (n : ℝ))} := by
      ext data
      simp [Bset]
    rw [hset]
    exact MeasurableSet.iInter (fun i => (hmeasi i).abs measurableSet_Iic)
  have hC_meas : ∀ n : ℕ, MeasurableSet (Cset n) := by
    intro n
    have h := (posterior_events_measurable_0538c9bb d n P_X sigma hsigma F (fun f hf => (hF f hf).1)
      prior f0 lam hlam_pos hlam_lt (m n) (eps n)
      (Real.exp ((-2 * (m n : ℝ) * Real.log (n : ℝ)) -
        (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2))).2.2
    simpa [Cset] using h
  have hA_meas : ∀ n : ℕ, 1 ≤ n → MeasurableSet (Aset n) := by
    intro n hn
    exact (hB_meas n hn).inter (hC_meas n)
  have hFn_pos : ∀ n : ℕ, 1 ≤ n → 0 < prior (Fn n) := by
    intro n hn
    have hp := hprior n hn
    have hpos : 0 < ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hle : ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) ≤ prior (Fn n) := by
      simpa [Fn] using hp
    exact lt_of_lt_of_le hpos hle
  have h_m_lt_n : ∀ n : ℕ, 1 ≤ n → m n < n := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv := hm n hn
    have hlt : (m n : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt hdiv heta_lt
    have hmul : (m n : ℝ) < (n : ℝ) := (div_lt_one hnpos).mp hlt
    exact_mod_cast hmul
  have h_m_le_n : ∀ n : ℕ, 1 ≤ n → m n ≤ n := fun n hn => le_of_lt (h_m_lt_n n hn)
  have hw_meas : ∀ n : ℕ, Measurable (thresholdWeight lam (tau n)) := by
    intro n
    unfold thresholdWeight
    fun_prop
  have h_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩
  have heps_le_F0 : ∀ᶠ n : ℕ in atTop, eps n ≤ F0 := by
    have hmem : Set.Iio F0 ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hF0_pos
    filter_upwards [heps_tendsto.eventually hmem] with n hn
    exact le_of_lt hn
  have hsqrtlog : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hdelta : 0 < (2 - Real.sqrt 3) * sigma := mul_pos (by linarith) hsigma
  have hbig : Tendsto (fun n : ℕ => (2 - Real.sqrt 3) * sigma * Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hdelta hsqrtlog
  have hbig_ev : ∀ᶠ n : ℕ in atTop, F0 ≤ (2 - Real.sqrt 3) * sigma * Real.sqrt (Real.log (n : ℝ)) :=
    hbig.eventually (Ici_mem_atTop F0)
  have h_tau_eventually : ∀ᶠ n : ℕ in atTop,
      F0 + sigma * Real.sqrt (3 * Real.log (n : ℝ)) ≤ tau n := by
    filter_upwards [hbig_ev, h_ge1] with n hb hn
    have hsqr : Real.sqrt (3 * Real.log (n : ℝ)) = Real.sqrt 3 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hmul : sigma * Real.sqrt (3 * Real.log (n : ℝ)) =
        (sigma * Real.sqrt 3) * Real.sqrt (Real.log (n : ℝ)) := by
      rw [hsqr]; ring
    calc F0 + sigma * Real.sqrt (3 * Real.log (n : ℝ))
        ≤ (2 - Real.sqrt 3) * sigma * Real.sqrt (Real.log (n : ℝ)) +
            sigma * Real.sqrt (3 * Real.log (n : ℝ)) := by linarith [hb]
      _ = 2 * sigma * Real.sqrt (Real.log (n : ℝ)) := by rw [hmul]; ring
      _ ≤ tau n := htau_lower n hn
  have hbig2 : Tendsto (fun n : ℕ => sigma * Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hsigma hsqrtlog
  have hbig2_ev : ∀ᶠ n : ℕ in atTop, F0 ≤ sigma * Real.sqrt (Real.log (n : ℝ)) :=
    hbig2.eventually (Ici_mem_atTop F0)
  have h_tau_sq_eventually : ∀ᶠ n : ℕ in atTop, 4 * F0 ^ 2 ≤ (tau n) ^ 2 := by
    filter_upwards [hbig2_ev, h_ge1] with n hb hn
    have hlow := htau_lower n hn
    have h2F0 : 2 * F0 ≤ tau n := by nlinarith
    have hnonneg : 0 ≤ 2 * F0 := by linarith [hF0_pos]
    have hsq := pow_le_pow_left₀ hnonneg h2F0 2
    nlinarith [hsq]
  have hf0_cont : Continuous (f0 : (Fin d → ℝ) → ℝ) := (hF f0 f0.2).1
  have hobs_meas : Measurable (fun p : (Fin d → ℝ) × ℝ =>
      (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2)) := by
    fun_prop
  haveI hobs_prob : IsProbabilityMeasure (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
    change IsProbabilityMeasure ((P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))).map
      (fun p : (Fin d → ℝ) × ℝ => (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2)))
    exact MeasureTheory.Measure.isProbabilityMeasure_map hobs_meas.aemeasurable
  have hclean_eq : ∀ n : ℕ,
      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanSampleLaw
          P_X (f0 : (Fin d → ℝ) → ℝ) sigma n =
        cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n := by
    intro n
    rfl
  have hprior_paper : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) ≤
        prior (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 (eps n)) := by
    intro n hn
    have h := hprior n hn
    rwa [hsup_eq (eps n)]
  have hpaperC : ∀ n : ℕ, 1 ≤ n →
      1 - Real.exp (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) ≤
        Measure.real (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) (Cset n) := by
    intro n hn
    have hp := PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.paper_40346c31fe1d4f39ad2e6f20307469ed
      P_X sigma hsigma F hF f0 F0 hF0_pos hF0 prior lam hlam_pos n (m n) hn eps (hprior_paper n hn)
    rwa [hclean_eq n] at hp
  have hC_compl_bound : ∀ n : ℕ, 1 ≤ n →
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ).toReal ≤
        Real.exp (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) := by
    intro n hn
    haveI hprob : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      infer_instance
    have hp := hpaperC n hn
    have hmeas := hC_meas n
    have hunion := MeasureTheory.measureReal_add_measureReal_compl
      (μ := cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) (s := Cset n) hmeas
    have huniv : MeasureTheory.Measure.real
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
    have hreal : MeasureTheory.Measure.real
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) (Cset n)ᶜ ≤
          Real.exp (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) := by
      linarith [hp, hunion, huniv]
    rwa [MeasureTheory.measureReal_def] at hreal
  have hB_compl_bound : ∀ n : ℕ, 2 ≤ n →
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ).toReal ≤
        (n : ℝ) ^ (1 - (3 / 2 : ℝ)) / Real.sqrt (3 * Real.log (n : ℝ)) := by
    intro n hn2
    have hn : 1 ≤ n := by omega
    haveI hprob : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      infer_instance
    have hξ := sample_coordinates_iid_gaussian_e791809a d P_X sigma hsigma F hF f0 n hn
    obtain ⟨hmeasi, hiindep, hmap⟩ := hξ
    have hmeasi' : ∀ i : Fin n, Measurable (fun data : SampleSpace d n => xi n i data) := by
      intro i
      simpa [xi] using hmeasi i
    have hiindep' : iIndepFun (fun (i : Fin n) (data : SampleSpace d n) => xi n i data)
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      simpa [xi] using hiindep
    have hmap' : ∀ i : Fin n,
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n).map (fun data : SampleSpace d n => xi n i data) =
          ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
      intro i
      simpa [xi] using hmap i
    have hfac := PaperProofTasks.job_paper_fac4b904b5294c829383cffee54a95ed.Statlib.Imported.paper_fac4b904b5294c829383cffee54a95ed
      n hn (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
      (fun (i : Fin n) (data : SampleSpace d n) => xi n i data) hmeasi' hiindep' hmap'
    have htail := hfac.2 (3 / 2 : ℝ) (by norm_num) (by omega)
    have hrad : 2 * (3 / 2 : ℝ) * Real.log (n : ℝ) = 3 * Real.log (n : ℝ) := by ring
    rw [hrad] at htail
    have hset : (Bset n)ᶜ = {ω : SampleSpace d n |
        ∃ i : Fin n, Real.sqrt (3 * Real.log (n : ℝ)) < |xi n i ω|} := by
      ext ω
      simp only [Set.mem_compl_iff, Bset, Set.mem_setOf_eq, not_forall, not_le]
    rw [MeasureTheory.measureReal_def] at htail
    rw [hset]
    exact htail
  have hB_tendsto : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (1 - (3 / 2 : ℝ)) / Real.sqrt (3 * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop
    have hlogtop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h3log : Tendsto (fun n : ℕ => 3 * Real.log (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hlogtop
    have hden : Tendsto (fun n : ℕ => Real.sqrt (3 * Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h3log
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (3 * Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) :=
      hden.inv_tendsto_atTop
    have hprod := h1.mul hinv
    have hprod' : Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (3 * Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) := by
      simpa using hprod
    have heq : (fun n : ℕ => (n : ℝ) ^ (1 - (3 / 2 : ℝ)) / Real.sqrt (3 * Real.log (n : ℝ))) =
        (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (3 * Real.log (n : ℝ)))⁻¹) := by
      funext n
      rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, div_eq_mul_inv]
    rw [heq]
    exact hprod'
  have hB_compl_tendsto : Tendsto (fun n : ℕ =>
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ).toReal) atTop (𝓝 0) := by
    have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := Filter.eventually_atTop.2 ⟨2, fun n hn => hn⟩
    have hnonneg : ∀ᶠ n : ℕ in atTop,
        0 ≤ (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ).toReal := by
      filter_upwards with n
      exact ENNReal.toReal_nonneg
    have hle : ∀ᶠ n : ℕ in atTop,
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ).toReal ≤
          (n : ℝ) ^ (1 - (3 / 2 : ℝ)) / Real.sqrt (3 * Real.log (n : ℝ)) := by
      filter_upwards [hge2] with n hn
      exact hB_compl_bound n hn
    exact squeeze_zero' hnonneg hle hB_tendsto
  have hC_compl_tendsto : Tendsto (fun n : ℕ =>
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ).toReal) atTop (𝓝 0) := by
    have hKpos : 0 < lam * (1 + lam) / (2 * sigma ^ 2) := by positivity
    have hscale : Tendsto (fun n : ℕ => (lam * (1 + lam) / (2 * sigma ^ 2)) *
        ((n : ℝ) * (eps n) ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hKpos heps_scale
    have hneg : Tendsto (fun n : ℕ => -((lam * (1 + lam) / (2 * sigma ^ 2)) *
        ((n : ℝ) * (eps n) ^ 2))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hscale
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((lam * (1 + lam) / (2 * sigma ^ 2)) *
        ((n : ℝ) * (eps n) ^ 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hnonneg : ∀ᶠ n : ℕ in atTop,
        0 ≤ (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ).toReal := by
      filter_upwards with n
      exact ENNReal.toReal_nonneg
    have hle : ∀ᶠ n : ℕ in atTop,
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ).toReal ≤
          Real.exp (-((lam * (1 + lam) / (2 * sigma ^ 2)) * ((n : ℝ) * (eps n) ^ 2))) := by
      filter_upwards [h_ge1] with n hn
      have h := hC_compl_bound n hn
      have harg : -(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2 =
          -((lam * (1 + lam) / (2 * sigma ^ 2)) * ((n : ℝ) * (eps n) ^ 2)) := by ring
      rwa [harg] at h
    exact squeeze_zero' hnonneg hle hexp
  have hDmeas : Measurable (fun f : ↥F =>
      renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
        (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) :=
    (renyi_divergence_measurable_cb11c440 d P_X sigma hsigma F hF f0 lam hlam_pos hlam_lt).2
  have hJbound : ∀ (n : ℕ), 1 ≤ n → ∀ (J : Finset (Fin n)), J.card ≤ m n →
      ∫⁻ data : SampleSpace d n,
        (∫⁻ f,
          ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
            ∑ i ∈ (Finset.univ \ J),
              ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
               (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))))
          ∂(prior.restrict (Bad n)))
      ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
      ≤ ENNReal.ofReal (Real.exp
          (-((1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)))) := by
    intro n hn J hJ
    haveI : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      infer_instance
    let Phi : SampleSpace d n → ↥F → ℝ := fun data f =>
      Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ (Finset.univ \ J),
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)))
    let g : SampleSpace d n → ℝ := fun data =>
      ∫ f, Phi data f ∂(prior.restrict (Bad n))
    let cleanI : SampleSpace d n → ENNReal := fun data =>
      ∫⁻ f, ENNReal.ofReal (Phi data f) ∂(prior.restrict (Bad n))
    let Dfun : ↥F → ℝ := fun f =>
      renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
        (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)
    let k : ℝ := ((n - J.card : ℕ) : ℝ)
    let Rfun : ↥F → ℝ := fun f => Real.exp (-(1 - lam) * k * Dfun f)
    let R : ℝ := ∫ f, Rfun f ∂(prior.restrict (Bad n))
    let c0 : ℝ := (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)
    have hchild := continuous_function_eval_parameter_measurable_301b3522 d n P_X sigma hsigma F hF
      prior f0 (Finset.univ \ J) lam hlam_pos (Bad n) (hBad_meas n)
    have hmeas_prod : Measurable (fun p : SampleSpace d n × ↥F => Phi p.1 p.2) := by
      simpa [Phi] using hchild.1
    have hcleanI_meas : Measurable cleanI := by
      simpa [cleanI, Phi] using hchild.2.1
    have hinner_int : ∀ data : SampleSpace d n, IntegrableOn (fun f : ↥F => Phi data f) (Bad n) prior := by
      intro data
      simpa [Phi] using hchild.2.2.1 data
    have hg_aesm : AEStronglyMeasurable g (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      simpa [g, Phi] using hchild.2.2.2
    have hcleanI_eq : ∀ data : SampleSpace d n, cleanI data = ENNReal.ofReal (g data) := by
      intro data
      have hnonneg : 0 ≤ᶠ[ae (prior.restrict (Bad n))] (fun f : ↥F => Phi data f) :=
        Filter.Eventually.of_forall (fun f => le_of_lt (Real.exp_pos _))
      have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hinner_int data) hnonneg
      simpa [cleanI, g, Phi] using hof.symm
    have hlin_toReal : (∫⁻ data : SampleSpace d n, cleanI data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)).toReal = ∫ data, g data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      have h_nonneg_g : 0 ≤ᶠ[ae (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)] g := by
        filter_upwards with data
        dsimp [g]
        apply MeasureTheory.integral_nonneg
        intro f
        exact le_of_lt (Real.exp_pos _)
      have h1 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae h_nonneg_g hg_aesm
      have hcongr : (∫⁻ data : SampleSpace d n, cleanI data
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) =
          ∫⁻ data : SampleSpace d n, ENNReal.ofReal (g data)
            ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
        apply MeasureTheory.lintegral_congr
        intro data
        exact hcleanI_eq data
      rw [hcongr]
      exact h1.symm
    have htensor : ∫ data, g data ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) = R := by
      have h := clean_numerator_renyi_tensorization_0e1571e3 d P_X sigma hsigma F
        (fun f hf => (hF f hf).1) prior f0 n hn J lam hlam_pos hlam_lt (Bad n) (hBad_meas n)
      simpa [g, Phi, Rfun, Dfun, k, R] using h
    have hDfun_meas : Measurable Dfun := by simpa [Dfun] using hDmeas
    have hRfun_meas : Measurable Rfun := by
      dsimp [Rfun]
      have hc : Measurable (fun f : ↥F => (-(1 - lam)) * k * Dfun f) := by
        have h := hDfun_meas.const_mul ((-(1 - lam)) * k)
        simpa [mul_assoc] using h
      exact Real.measurable_exp.comp hc
    have hpoint : ∀ f ∈ Bad n, Rfun f ≤ Real.exp (-c0) := by
      intro f hf
      have hmem := hf
      dsimp [Bad] at hmem
      dsimp [Rfun, Dfun, k, c0]
      have hX_nonneg : 0 ≤ ((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2 := by positivity
      have hpos1 : 0 < 1 - lam := by linarith
      have hmem2 : M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2) ≤
          (1 - lam) * renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
        have hmul := mul_le_mul_of_nonneg_left hmem (le_of_lt hpos1)
        have hleft : (1 - lam) * (M / (1 - lam) *
            (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2)) =
            M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2) := by
          field_simp [ne_of_gt hpos1]
        linarith
      have hJle : J.card ≤ n := le_of_lt (lt_of_le_of_lt hJ (h_m_lt_n n hn))
      have hk_ge : (1 - eta) * (n : ℝ) ≤ k := by
        have hcast : k = (n : ℝ) - (J.card : ℝ) := by
          dsimp [k]
          rw [Nat.cast_sub hJle]
        rw [hcast]
        have hJle_m : (J.card : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hJ
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hm_le_eta : (m n : ℝ) ≤ eta * (n : ℝ) := by
          have h := hm n hn
          have h2 := (div_le_iff₀ hnpos).mp h
          simpa [mul_comm] using h2
        linarith
      have hk_nonneg : 0 ≤ k := by
        have h1 : 0 ≤ 1 - eta := by linarith
        have hn0 : 0 ≤ (n : ℝ) := by positivity
        have := mul_nonneg h1 hn0
        linarith
      have hM_X_nonneg : 0 ≤ M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2) :=
        mul_nonneg (le_of_lt hM_pos) hX_nonneg
      have hstep1 : ((1 - eta) * (n : ℝ)) * (M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2)) ≤
          k * ((1 - lam) * renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) := by
        calc
          ((1 - eta) * (n : ℝ)) * (M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2))
              ≤ k * (M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2)) :=
                mul_le_mul_of_nonneg_right hk_ge hM_X_nonneg
          _ ≤ k * ((1 - lam) * renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) :=
                mul_le_mul_of_nonneg_left hmem2 hk_nonneg
      have hstep1_eq : ((1 - eta) * (n : ℝ)) *
          (M * (((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2)) =
          (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2) := by
        have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        field_simp [hnne]
      have hc0le : c0 ≤ k * ((1 - lam) * renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) := by
        dsimp [c0]
        rw [← hstep1_eq]
        exact hstep1
      have hprod_eq : k * ((1 - lam) * renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) =
          (1 - lam) * k * renyiDivergence lam (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by ring
      have hc0le' : c0 ≤ (1 - lam) * k * renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
        rwa [hprod_eq] at hc0le
      have hneg : -(1 - lam) * k * renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) ≤ -c0 := by
        rw [show -(1 - lam) * k * renyiDivergence lam
            (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) =
            -((1 - lam) * k * renyiDivergence lam
              (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
              (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) by ring]
        exact neg_le_neg hc0le'
      exact Real.exp_le_exp.mpr hneg
    have hRfun_int : IntegrableOn Rfun (Bad n) prior := by
      refine MeasureTheory.Integrable.of_bound ?_ (Real.exp (-c0)) ?_
      · exact hRfun_meas.aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem (hBad_meas n)] with f hf
        rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
        exact hpoint f hf
    have hconst_int : IntegrableOn (fun _ : ↥F => Real.exp (-c0)) (Bad n) prior := by
      refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable
        (Real.exp (-c0)) ?_
      filter_upwards with f
      rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hR_le : R ≤ Real.exp (-c0) := by
      have hae_le : Rfun ≤ᵐ[prior.restrict (Bad n)] (fun _ : ↥F => Real.exp (-c0)) := by
        filter_upwards [MeasureTheory.ae_restrict_mem (hBad_meas n)] with f hf
        exact hpoint f hf
      have hmono : ∫ f, Rfun f ∂(prior.restrict (Bad n)) ≤
          ∫ f, Real.exp (-c0) ∂(prior.restrict (Bad n)) :=
        MeasureTheory.integral_mono_ae hRfun_int hconst_int hae_le
      have hconst_val : ∫ f, Real.exp (-c0) ∂(prior.restrict (Bad n)) =
          prior.real (Bad n) * Real.exp (-c0) := by
        have h := MeasureTheory.integral_const (μ := prior.restrict (Bad n)) (c := Real.exp (-c0))
        have huniv : (prior.restrict (Bad n)).real Set.univ = prior.real (Bad n) := by
          rw [measureReal_def, measureReal_def]
          congr 1
          rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
          simp
        simpa [huniv, smul_eq_mul] using h
      have hreal_le : prior.real (Bad n) ≤ 1 := by
        rw [measureReal_def]
        have hle1 : prior (Bad n) ≤ 1 := by
          have h := measure_mono (Set.subset_univ (Bad n)) (μ := prior)
          simpa [measure_univ] using h
        exact ENNReal.toReal_mono (by simp) hle1
      have hmul_le : prior.real (Bad n) * Real.exp (-c0) ≤ 1 * Real.exp (-c0) :=
        mul_le_mul_of_nonneg_right hreal_le (le_of_lt (Real.exp_pos _))
      calc
        R ≤ ∫ f, Real.exp (-c0) ∂(prior.restrict (Bad n)) := hmono
        _ = prior.real (Bad n) * Real.exp (-c0) := hconst_val
        _ ≤ 1 * Real.exp (-c0) := hmul_le
        _ = Real.exp (-c0) := one_mul _
    have hRpos_of_nonzero (hpos : prior (Bad n) ≠ 0) : 0 < R := by
      have hpos' : 0 < prior (Bad n) := pos_iff_ne_zero.mpr hpos
      have hsupp : Function.support Rfun = Set.univ := by
        apply Set.eq_univ_of_forall
        intro f
        simp [Function.mem_support, Rfun]
      have hmeasure_supp : 0 < (prior.restrict (Bad n)) (Function.support Rfun) := by
        rw [hsupp]
        have huniv : (prior.restrict (Bad n)) Set.univ = prior (Bad n) := by
          rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
          simp
        simpa [huniv] using hpos'
      have hRfun_nonneg_ae : 0 ≤ᵐ[prior.restrict (Bad n)] Rfun :=
        Filter.Eventually.of_forall (fun f => le_of_lt (Real.exp_pos _))
      have hposInt : 0 < ∫ f, Rfun f ∂(prior.restrict (Bad n)) := by
        rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hRfun_nonneg_ae hRfun_int]
        exact hmeasure_supp
      simpa [R] using hposInt
    by_cases hS0 : prior (Bad n) = 0
    · have hzeroI : ∀ data : SampleSpace d n, cleanI data = 0 := by
        intro data
        change ∫⁻ f, ENNReal.ofReal (Phi data f) ∂(prior.restrict (Bad n)) = 0
        rw [MeasureTheory.Measure.restrict_eq_zero.mpr hS0]
        simp
      have hzero : (∫⁻ data : SampleSpace d n, cleanI data
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) = 0 := by
        have hz : (∫⁻ data : SampleSpace d n, cleanI data
            ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) =
            ∫⁻ data : SampleSpace d n, (0 : ENNReal)
              ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
          apply MeasureTheory.lintegral_congr
          intro data
          exact hzeroI data
        simpa using hz
      rw [hzero]
      exact zero_le _
    · have hlin_ne_top : (∫⁻ data : SampleSpace d n, cleanI data
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) ≠ ⊤ := by
        intro htop
        have hRpos : 0 < R := hRpos_of_nonzero hS0
        have hto := hlin_toReal
        rw [htop] at hto
        have hzeroR : (⊤ : ENNReal).toReal = 0 := by simp
        rw [hzeroR] at hto
        rw [htensor] at hto
        linarith
      have hfun_value : (∫⁻ data : SampleSpace d n, cleanI data
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) = ENNReal.ofReal R := by
        have hof := ENNReal.ofReal_toReal hlin_ne_top
        rw [hlin_toReal] at hof
        rw [htensor] at hof
        exact hof.symm
      rw [hfun_value]
      apply ENNReal.ofReal_le_ofReal
      simpa [c0] using hR_le
  have hJcount : ∀ n : ℕ, 1 ≤ n →
      ((Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)).card : ℝ) ≤
        Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    let Jset : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)
    change (Jset.card : ℝ) ≤ Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ))
    have hmaps : Set.MapsTo (fun J : Finset (Fin n) => J.card) (↑Jset)
        (↑(Finset.range (m n + 1))) := by
      intro J hJ
      have hJmem : J ∈ Jset := hJ
      dsimp [Jset] at hJmem
      rw [Finset.mem_filter] at hJmem
      have hJle : J.card ≤ m n := hJmem.2
      rw [Finset.mem_coe, Finset.mem_range]
      change J.card < m n + 1
      omega
    have hcard_eq_sum : Jset.card = ∑ k ∈ Finset.range (m n + 1), n.choose k := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Jset) (t := Finset.range (m n + 1))
        (f := fun J : Finset (Fin n) => J.card) hmaps]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hset : Finset.filter (fun J : Finset (Fin n) => J.card = k) Jset =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
        ext J
        constructor
        · intro hJ
          rw [Finset.mem_filter] at hJ
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ J, hJ.2⟩
        · intro hJ
          rw [Finset.mem_powersetCard] at hJ
          rw [Finset.mem_filter]
          refine ⟨?_, hJ.2⟩
          dsimp [Jset]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ J, by omega⟩
      rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum_choose_le : ∑ k ∈ Finset.range (m n + 1), n.choose k ≤
        ∑ k ∈ Finset.range (m n + 1), n ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.choose_le_pow n k
    have hsum_pow_le : ∑ k ∈ Finset.range (m n + 1), n ^ k ≤
        (m n + 1) * n ^ (m n) := by
      calc
        ∑ k ∈ Finset.range (m n + 1), n ^ k
            ≤ ∑ k ∈ Finset.range (m n + 1), n ^ (m n) := by
              apply Finset.sum_le_sum
              intro k hk
              have hk_le : k ≤ m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              exact Nat.pow_le_pow_right (by omega : 0 < n) hk_le
        _ = (m n + 1) * n ^ (m n) := by
              rw [Finset.sum_const, Finset.card_range]
              simp
    have hcard_nat : Jset.card ≤ (m n + 1) * n ^ (m n) := by
      rw [hcard_eq_sum]
      exact le_trans hsum_choose_le hsum_pow_le
    by_cases hm0 : m n = 0
    · have hcard1 : Jset.card = 1 := by
        rw [hcard_eq_sum, hm0]
        simp
      have hrhs1 : Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) = 1 := by
        rw [hm0]
        simp
      rw [hrhs1]
      have : (Jset.card : ℝ) = 1 := by rw [hcard1]; norm_num
      exact this.le
    · have hmpos : 1 ≤ m n := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_lt : m n < n := h_m_lt_n n hn
      have hcard_nat2 : Jset.card ≤ n ^ (2 * m n) := by
        calc
          Jset.card ≤ (m n + 1) * n ^ (m n) := hcard_nat
          _ ≤ n * n ^ (m n) := Nat.mul_le_mul_right _ (by omega)
          _ = n ^ (m n + 1) := by rw [Nat.pow_succ, mul_comm]
          _ ≤ n ^ (2 * m n) := by
                exact Nat.pow_le_pow_right (by omega : 0 < n) (by omega)
      have h_e : ((n : ℝ) ^ (2 * m n)) =
          Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        calc
          ((n : ℝ) ^ (2 * m n)) = (Real.exp (Real.log (n : ℝ))) ^ (2 * m n) := by
            rw [Real.exp_log hnpos]
          _ = Real.exp (((2 * m n : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul]
          _ = Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) := by
            congr 1
            push_cast
            ring
      have hcard_cast : (Jset.card : ℝ) ≤ (n : ℝ) ^ (2 * m n) := by
        have hsub : ((Jset.card : ℕ) : ℝ) ≤ ((n ^ (2 * m n) : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat2
        simpa using hsub
      calc
        (Jset.card : ℝ) ≤ (n : ℝ) ^ (2 * m n) := hcard_cast
        _ = Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) := h_e
  have hCleanMaxBound : ∀ n : ℕ, 1 ≤ n →
      ∫⁻ data : SampleSpace d n,
        (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
          ∫⁻ f, ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
            ∑ i ∈ (Finset.univ \ J),
              ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
               (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))))
            ∂(prior.restrict (Bad n)))
      ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
      ≤ ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) -
          ((1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)))) := by
    intro n hn
    haveI : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      infer_instance
    let μc : Measure (SampleSpace d n) := cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
    let Jset : Finset (Finset (Fin n)) := Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)
    let I : Finset (Fin n) → SampleSpace d n → ENNReal := fun J data =>
      ∫⁻ f, ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ (Finset.univ \ J),
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))))
        ∂(prior.restrict (Bad n))
    let c0 : ℝ := (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)
    change ∫⁻ data : SampleSpace d n, (⨆ J ∈ Jset, I J data) ∂μc ≤
      ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0))
    have hI_meas : ∀ J : Finset (Fin n), J.card ≤ m n → Measurable (I J) := by
      intro J hJ
      have hchild := continuous_function_eval_parameter_measurable_301b3522 d n P_X sigma hsigma F hF
        prior f0 (Finset.univ \ J) lam hlam_pos (Bad n) (hBad_meas n)
      simpa [I] using hchild.2.1
    have hle_sum : ∀ data : SampleSpace d n,
        (⨆ J ∈ Jset, I J data) ≤ ∑ J ∈ Jset, I J data := by
      intro data
      apply iSup_le
      intro J
      apply iSup_le
      intro hJmem
      exact Finset.single_le_sum (f := fun K => I K data) (fun K hK => zero_le _) hJmem
    have hInt1 : (∫⁻ data : SampleSpace d n, (⨆ J ∈ Jset, I J data) ∂μc) ≤
        ∫⁻ data : SampleSpace d n, (∑ J ∈ Jset, I J data) ∂μc :=
      MeasureTheory.lintegral_mono hle_sum
    have hsum_lin : (∫⁻ data : SampleSpace d n, (∑ J ∈ Jset, I J data) ∂μc) =
        ∑ J ∈ Jset, ∫⁻ data : SampleSpace d n, I J data ∂μc := by
      refine MeasureTheory.lintegral_finset_sum (μ := μc) (s := Jset)
        (f := fun J : Finset (Fin n) => I J) ?_
      intro J hJmem
      have hJmem' : J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n) := by
        simpa [Jset] using hJmem
      exact hI_meas J (Finset.mem_filter.mp hJmem').2
    have hsum_le : (∑ J ∈ Jset, ∫⁻ data : SampleSpace d n, I J data ∂μc) ≤
        ∑ J ∈ Jset, ENNReal.ofReal (Real.exp (-c0)) := by
      apply Finset.sum_le_sum
      intro J hJmem
      have hJmem' : J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n) := by
        simpa [Jset] using hJmem
      have hJ : J.card ≤ m n := (Finset.mem_filter.mp hJmem').2
      have hb := hJbound n hn J hJ
      simpa [I, μc] using hb
    have hconst_sum : (∑ J ∈ Jset, ENNReal.ofReal (Real.exp (-c0))) =
        (Jset.card : ENNReal) * ENNReal.ofReal (Real.exp (-c0)) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]
    have hcard_enn : (Jset.card : ENNReal) ≤
        ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ))) := by
      have hcoe : (Jset.card : ENNReal) = ENNReal.ofReal ((Jset.card : ℕ) : ℝ) := by
        simpa using (ENNReal.ofReal_natCast (Jset.card)).symm
      rw [hcoe]
      apply ENNReal.ofReal_le_ofReal
      simpa [Jset] using hJcount n hn
    have hfactor_le : (Jset.card : ENNReal) * ENNReal.ofReal (Real.exp (-c0)) ≤
        ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0)) := by
      refine le_trans (mul_le_mul_right' hcard_enn (ENNReal.ofReal (Real.exp (-c0)))) ?_
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      congr 1
      rw [show 2 * (m n : ℝ) * Real.log (n : ℝ) - c0 =
          2 * (m n : ℝ) * Real.log (n : ℝ) + (-c0) by ring, Real.exp_add]
    calc
      (∫⁻ data : SampleSpace d n, (⨆ J ∈ Jset, I J data) ∂μc)
          ≤ ∫⁻ data : SampleSpace d n, (∑ J ∈ Jset, I J data) ∂μc := hInt1
      _ = ∑ J ∈ Jset, ∫⁻ data : SampleSpace d n, I J data ∂μc := hsum_lin
      _ ≤ ∑ J ∈ Jset, ENNReal.ofReal (Real.exp (-c0)) := hsum_le
      _ = (Jset.card : ENNReal) * ENNReal.ofReal (Real.exp (-c0)) := hconst_sum
      _ ≤ ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0)) := hfactor_le
  have hf0_bound : ∀ x : Fin d → ℝ, |(f0 : (Fin d → ℝ) → ℝ) x| ≤ F0 := by
    intro x
    have hle_sup : ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) x| ≤ supNorm (f0 : (Fin d → ℝ) → ℝ) :=
      le_iSup (fun y : Fin d → ℝ => ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) y|) x
    have h1 : ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) x| ≤ ENNReal.ofReal F0 :=
      le_trans hle_sup hF0
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hF0_pos)).mp h1
  have hA_compl_tendsto : Tendsto (fun n : ℕ =>
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ).toReal) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ =>
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ).toReal +
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ).toReal) atTop (𝓝 0) := by
      simpa using hB_compl_tendsto.add hC_compl_tendsto
    refine squeeze_zero' ?hnonneg ?hle hsum
    · filter_upwards with n
      exact ENNReal.toReal_nonneg
    · filter_upwards with n
      haveI : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
        change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
        infer_instance
      have hsub : (Aset n)ᶜ = (Bset n)ᶜ ∪ (Cset n)ᶜ := by
        dsimp [Aset]
        rw [Set.compl_inter]
      have hle : (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ) ≤
          (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ) +
          (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ) := by
        rw [hsub]
        exact measure_union_le _ _
      have hBfin : (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ) ≠ ⊤ :=
        measure_ne_top _ _
      have hCfin : (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ) ≠ ⊤ :=
        measure_ne_top _ _
      have htop : (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Bset n)ᶜ) +
          (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Cset n)ᶜ) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hBfin, hCfin⟩
      have h := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_add hBfin hCfin] at h
  have hw_eq_of_abs_le : ∀ (n : ℕ) (y : ℝ), 0 < tau n → |y| ≤ tau n →
      thresholdWeight lam (tau n) y = lam := by
    intro n y htau hle
    unfold thresholdWeight
    have hz : (y / tau n) ^ 2 ≤ 1 := by
      have hz_abs : |y / tau n| ≤ 1 := by
        rw [abs_div, abs_of_pos htau]
        rw [div_le_one htau]
        exact hle
      have hb := abs_le.mp hz_abs
      have h1 : 0 ≤ 1 - y / tau n := by linarith [hb.2]
      have h2 : 0 ≤ 1 + y / tau n := by linarith [hb.1]
      have hmul : 0 ≤ (1 - y / tau n) * (1 + y / tau n) := mul_nonneg h1 h2
      have hsq : (1 - y / tau n) * (1 + y / tau n) = 1 - (y / tau n) ^ 2 := by ring
      nlinarith [hsq]
    rw [max_eq_left hz]
    simp
  have hB_weight : ∀ᶠ n : ℕ in atTop,
      ∀ data : SampleSpace d n, data ∈ Bset n →
        ∀ i : Fin n, thresholdWeight lam (tau n) ((data i).2) = lam := by
    filter_upwards [h_ge1, h_tau_eventually] with n hn htau
    intro data hdata i
    have hB : ∀ j : Fin n, |xi n j data| ≤ Real.sqrt (3 * Real.log (n : ℝ)) := hdata
    have hxi_abs : |(data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1| / sigma ≤
        Real.sqrt (3 * Real.log (n : ℝ)) := by
      have h := hB i
      dsimp [xi] at h
      rwa [abs_div, abs_of_pos hsigma] at h
    have hdiff := (div_le_iff₀ hsigma).mp hxi_abs
    have hdiff2 : |(data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1| ≤
        sigma * Real.sqrt (3 * Real.log (n : ℝ)) := by
      simpa [mul_comm] using hdiff
    have hdecomp : (data i).2 = (f0 : (Fin d → ℝ) → ℝ) (data i).1 +
        ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1) := by ring
    have hyle : |(data i).2| ≤ tau n := by
      calc
        |(data i).2| = |(f0 : (Fin d → ℝ) → ℝ) (data i).1 +
            ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1)| :=
            congrArg (fun t : ℝ => |t|) hdecomp
        _ ≤ |(f0 : (Fin d → ℝ) → ℝ) (data i).1| +
            |(data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1| := abs_add_le _ _
        _ ≤ F0 + sigma * Real.sqrt (3 * Real.log (n : ℝ)) :=
            add_le_add (hf0_bound _) hdiff2
        _ ≤ tau n := htau
    exact hw_eq_of_abs_le n ((data i).2) (htau_pos n hn) hyle
  have hI_weight_eq : ∀ᶠ n : ℕ in atTop,
      ∀ data : SampleSpace d n, data ∈ Bset n →
        ∀ J : Finset (Fin n), ∀ B : Set ↥F,
          Iweight n J data B = Ilambda n J data B := by
    filter_upwards [hB_weight] with n hBn data hdata J B
    have hsum : ∀ f : ↥F,
        (∑ i ∈ J, thresholdWeight lam (tau n) ((data i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)))
        = lam * ∑ i ∈ J,
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)) := by
      intro f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hBn data hdata i]
    dsimp [Iweight, Ilambda]
    apply MeasureTheory.lintegral_congr
    intro f
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    rw [hsum f]
    ring
  have hpost_eq : ∀ (n : ℕ) (data : SampleSpace d n),
      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum
          F prior f0 sigma lam data (m n)
          (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 (eps n))
      = ⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
          Ilambda n (Finset.univ \ J) data (Fn n) := by
    intro n data
    unfold PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum
    have hInt : ∀ J : {J : Finset (Fin n) // J.card ≤ m n},
        PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorIntegral
            F prior f0 sigma lam data (Finset.univ \ ↑J)
            (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 (eps n))
        = Ilambda n (Finset.univ \ ↑J) data (Fn n) := by
      intro J
      unfold PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorIntegral
      let s : Set ↥F := {f : ↥F | supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal (eps n)}
      have hFn_s : Fn n = s := rfl
      have hsup_s : PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet F f0 (eps n) = s := hsup_eq (eps n)
      rw [hFn_s, hsup_s]
      dsimp [Ilambda]
      rw [← MeasureTheory.lintegral_indicator (hFn_meas n)]
      apply MeasureTheory.lintegral_congr
      intro f
      by_cases hf : f ∈ s
      · rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf]
        apply congrArg ENNReal.ofReal
        apply congrArg Real.exp
        simp only [PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss]
        rw [Finset.sum_sub_distrib]
        ring
      · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hf]
    simp_rw [hInt]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [iInf_subtype]
  have hInvBound : ∀ᶠ n : ℕ in atTop,
      ∀ data : SampleSpace d n, data ∈ Aset n →
        (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))⁻¹ ≤
          ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
            (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) := by
    filter_upwards [hI_weight_eq] with n hIeq data hdata
    have hB : data ∈ Bset n := hdata.1
    have hC : data ∈ Cset n := hdata.2
    have hden_eq : (⨅ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n),
        Iweight n (Finset.univ \ J) data (Fn n))
        = (⨅ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n),
        Ilambda n (Finset.univ \ J) data (Fn n)) := by
      apply iInf_congr
      intro J
      apply iInf_congr
      intro hJ
      exact hIeq data hB (Finset.univ \ J) (Fn n)
    let X : ℝ := 2 * (m n : ℝ) * Real.log (n : ℝ) +
      (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2
    have hC' := hC
    dsimp [Cset] at hC'
    rw [hpost_eq n data] at hC'
    have hden_le : ENNReal.ofReal (Real.exp (-X)) ≤
        (⨅ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n),
          Ilambda n (Finset.univ \ J) data (Fn n)) := by
      have hnegX : -X = (-2 * (m n : ℝ) * Real.log (n : ℝ)) -
          (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2 := by
        dsimp [X]
        ring
      rw [hnegX]
      exact hC'
    rw [hden_eq]
    have hc_inv : (ENNReal.ofReal (Real.exp (-X)))⁻¹ = ENNReal.ofReal (Real.exp X) := by
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos (-X))]
      congr 1
      rw [Real.exp_neg, inv_inv]
    calc
      (⨅ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n),
          Ilambda n (Finset.univ \ J) data (Fn n))⁻¹
          ≤ (ENNReal.ofReal (Real.exp (-X)))⁻¹ := (ENNReal.inv_le_inv).mpr hden_le
      _ = ENNReal.ofReal (Real.exp X) := hc_inv
  have hIntegrandBound : ∀ᶠ n : ℕ in atTop, ∀ data : SampleSpace d n,
      ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
          Iweight n (Finset.univ \ J) data (Bad n)) /
        (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
          Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
      ≤ (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
          Ilambda n (Finset.univ \ J) data (Bad n)) *
          ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
            (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) := by
    filter_upwards [hInvBound, hI_weight_eq] with n hInv hIeq data
    let Jset : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)
    change ((⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) /
        (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
      ≤ (⨆ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Bad n)) *
          ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
            (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2))
    by_cases hdata : data ∈ Aset n
    · have hB : data ∈ Bset n := hdata.1
      have hnum_eq : (⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) =
          (⨆ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Bad n)) := by
        apply iSup_congr
        intro J
        apply iSup_congr
        intro hJ
        exact hIeq data hB (Finset.univ \ J) (Bad n)
      have hden_eq : (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n)) =
          (⨅ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Fn n)) := by
        apply iInf_congr
        intro J
        apply iInf_congr
        intro hJ
        exact hIeq data hB (Finset.univ \ J) (Fn n)
      have hinv := hInv data hdata
      have hinv' : (⨅ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Fn n))⁻¹ ≤
          ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
            (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) := by
        have hinv'' : (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))⁻¹ ≤
            ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
              (1 + (lam * (1 + lam)) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) := by
          simpa [Jset] using hinv
        rwa [hden_eq] at hinv''
      rw [hnum_eq, hden_eq, Set.indicator_of_mem hdata, mul_one]
      rw [div_eq_mul_inv]
      exact mul_le_mul_left' hinv'
        (⨆ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Bad n))
    · rw [Set.indicator_of_notMem hdata, mul_zero]
      exact zero_le _
  have hRatioBound : ∀ᶠ n : ℕ in atTop,
      (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
      ≤ ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
            A1 * (n : ℝ) * (eps n) ^ 2)) *
          ∫⁻ data : SampleSpace d n,
            (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
              Ilambda n (Finset.univ \ J) data (Bad n))
            ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
    filter_upwards [hIntegrandBound] with n hIB
    let μc : Measure (SampleSpace d n) := cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
    let Jset : Finset (Finset (Fin n)) := Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)
    let MaxL : SampleSpace d n → ENNReal := fun data =>
      ⨆ J ∈ Jset, Ilambda n (Finset.univ \ J) data (Bad n)
    let E : ENNReal := ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
      A1 * (n : ℝ) * (eps n) ^ 2))
    have hIlam_meas : ∀ J : Finset (Fin n),
        Measurable (fun data : SampleSpace d n => Ilambda n (Finset.univ \ J) data (Bad n)) := by
      intro J
      have hchild := continuous_function_eval_parameter_measurable_301b3522 d n P_X sigma hsigma F hF
        prior f0 (Finset.univ \ J) lam hlam_pos (Bad n) (hBad_meas n)
      simpa [Ilambda] using hchild.2.1
    have hMaxL_meas : Measurable MaxL := by
      dsimp [MaxL]
      refine Measurable.biSup (s := (Jset : Set (Finset (Fin n))))
        (f := fun J data => Ilambda n (Finset.univ \ J) data (Bad n)) ?_ ?_
      · exact (Finset.finite_toSet Jset).countable
      · intro J hJ
        exact hIlam_meas J
    have hpoint : ∀ data : SampleSpace d n,
        ((⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data ≤ E * MaxL data := by
      intro data
      have h := hIB data
      have h' : ((⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data ≤ MaxL data * E := by
        simpa [Jset, MaxL, E, A1] using h
      simpa [mul_comm] using h'
    have hIntLe : (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data ∂μc)
        ≤ ∫⁻ data : SampleSpace d n, E * MaxL data ∂μc :=
      MeasureTheory.lintegral_mono hpoint
    calc
      (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ Jset, Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ Jset, Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data ∂μc)
          ≤ ∫⁻ data : SampleSpace d n, E * MaxL data ∂μc := hIntLe
      _ = E * ∫⁻ data : SampleSpace d n, MaxL data ∂μc := by
            rw [MeasureTheory.lintegral_const_mul]
            exact hMaxL_meas
  have hRatioTimesMax : ∀ᶠ n : ℕ in atTop,
      (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
      ≤ ENNReal.ofReal (Real.exp (4 * (m n : ℝ) * Real.log (n : ℝ) +
          A1 * (n : ℝ) * (eps n) ^ 2 -
          (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) := by
    filter_upwards [hRatioBound, h_ge1] with n hRat hn
    have hClean := hCleanMaxBound n hn
    let c0 : ℝ := (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)
    let E : ENNReal := ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) +
      A1 * (n : ℝ) * (eps n) ^ 2))
    have hStep1 : (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
        ≤ E * (∫⁻ data : SampleSpace d n,
            (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
              Ilambda n (Finset.univ \ J) data (Bad n))
            ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) := by
      simpa [E] using hRat
    have hStep2 : E * (∫⁻ data : SampleSpace d n,
          (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Ilambda n (Finset.univ \ J) data (Bad n))
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
        ≤ E * ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0)) := by
      refine mul_le_mul_left' ?_ E
      simpa only [Ilambda, c0] using hClean
    have hEB : E * ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0)) =
        ENNReal.ofReal (Real.exp (4 * (m n : ℝ) * Real.log (n : ℝ) +
          A1 * (n : ℝ) * (eps n) ^ 2 - c0)) := by
      dsimp [E]
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      congr 1
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
          ≤ E * (∫⁻ data : SampleSpace d n,
            (⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
              Ilambda n (Finset.univ \ J) data (Bad n))
            ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)) := hStep1
      _ ≤ E * ENNReal.ofReal (Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ) - c0)) := hStep2
      _ = ENNReal.ofReal (Real.exp (4 * (m n : ℝ) * Real.log (n : ℝ) +
            A1 * (n : ℝ) * (eps n) ^ 2 - c0)) := hEB
      _ = ENNReal.ofReal (Real.exp (4 * (m n : ℝ) * Real.log (n : ℝ) +
            A1 * (n : ℝ) * (eps n) ^ 2 -
            (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) := by
              rfl
  have h_log_bound : ∀ n : ℕ, 1 ≤ n →
      4 * Real.log (n : ℝ) ≤ (tau n) ^ 2 / sigma ^ 2 := by
    intro n hn
    have hlow := htau_lower n hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hsq : (2 * sigma * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (tau n) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hlow 2
    have hslhs : (2 * sigma * Real.sqrt (Real.log (n : ℝ))) ^ 2 =
        4 * sigma ^ 2 * Real.log (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nonneg]
      norm_num
    rw [hslhs] at hsq
    have hdiv := div_le_div_of_nonneg_right hsq (le_of_lt hsig2)
    have hleft : (4 * sigma ^ 2 * Real.log (n : ℝ)) / sigma ^ 2 =
        4 * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hsig2]
    rwa [hleft] at hdiv
  have h_log_eventually : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (n : ℝ) ≤ (tau n) ^ 2 / sigma ^ 2 :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => h_log_bound n hn⟩
  have hPointwiseT : ∀ᶠ n : ℕ in atTop,
      ∀ T : Adversary d n (m n) ΩU,
        (∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
        ≤ ENNReal.ofReal (Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) +
          cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ := by
    filter_upwards [h_ge1, heps_le_F0, h_tau_sq_eventually, h_log_eventually, hRatioTimesMax]
      with n hn hEps hTauSq hLog hRatioB
    intro T
    have hAdv := adversarial_complement_posterior_bound_32907474 d n hn P_X sigma hsigma F hF prior f0
      F0 hF0_pos hF0 (m n) (h_m_le_n n hn) lam hlam_pos hlam_lt (tau n) (htau_pos n hn)
      (thresholdWeight lam (tau n)) (hw_meas n) (hw_nonneg n) (hw_le n) (hw_moment n hn)
      (eps n) (le_of_lt (heps_pos n hn)) hEps (hFn_meas n) (hFn_pos n hn)
      (Bad n) (hBad_meas n) (Aset n) (hA_meas n hn) ΩU nu T
    let Rint : ENNReal := ∫⁻ data : SampleSpace d n,
        ((⨆ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Bad n)) /
          (⨅ J ∈ (Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m n)),
            Iweight n (Finset.univ \ J) data (Fn n))) *
          (Aset n).indicator (fun _ => (1 : ENNReal)) data
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
    let Fac : ENNReal := ENNReal.ofReal (Real.exp ((m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2)))
    let Bexp : ℝ := 4 * (m n : ℝ) * Real.log (n : ℝ) + A1 * (n : ℝ) * (eps n) ^ 2 -
      (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)
    have hAdvClean : (∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
        ≤ Fac * Rint + cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ := by
      simpa only [generalizedPosterior, weightedLoss, Iweight, Fn, Rint, Fac] using hAdv
    have hRint_le : Rint ≤ ENNReal.ofReal (Real.exp Bexp) := by
      simpa only [Rint, Bexp] using hRatioB
    have hFacMul_le : Fac * Rint ≤ Fac * ENNReal.ofReal (Real.exp Bexp) :=
      mul_le_mul_left' hRint_le Fac
    have hFacEq : Fac * ENNReal.ofReal (Real.exp Bexp) =
        ENNReal.ofReal (Real.exp (((m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2)) + Bexp)) := by
      dsimp [Fac]
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      congr 1
      rw [Real.exp_add]
    let X : ℝ := (m n : ℝ) * (tau n) ^ 2
    let Y : ℝ := (n : ℝ) * (eps n) ^ 2
    have hExpLe : (m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2) + Bexp ≤ -(X + Y) := by
      have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
      have hY_nonneg : 0 ≤ Y := by dsimp [Y]; positivity
      have hlamcoef_nonneg : 0 ≤ (m n : ℝ) * lam / sigma ^ 2 := by positivity
      have hTerm1 : (m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2) ≤
          (2 * lam / sigma ^ 2) * X := by
        have hsum_le : (tau n) ^ 2 + 4 * F0 ^ 2 ≤ 2 * (tau n) ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le hlamcoef_nonneg
        calc
          (m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2)
              ≤ (m n : ℝ) * lam / sigma ^ 2 * (2 * (tau n) ^ 2) := hmul
          _ = (2 * lam / sigma ^ 2) * X := by dsimp [X]; ring
      have hTerm2 : 4 * (m n : ℝ) * Real.log (n : ℝ) ≤ (1 / sigma ^ 2) * X := by
        have hm_nonneg : 0 ≤ (m n : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hLog hm_nonneg
        calc
          4 * (m n : ℝ) * Real.log (n : ℝ) = (m n : ℝ) * (4 * Real.log (n : ℝ)) := by ring
          _ ≤ (m n : ℝ) * ((tau n) ^ 2 / sigma ^ 2) := h1
          _ = (1 / sigma ^ 2) * X := by dsimp [X]; ring
      have hA0_eq : A0 = (2 * lam / sigma ^ 2) + (1 / sigma ^ 2) := by
        dsimp [A0]
        ring
      have hTermSum : (m n : ℝ) * lam / sigma ^ 2 * ((tau n) ^ 2 + 4 * F0 ^ 2) +
          4 * (m n : ℝ) * Real.log (n : ℝ) ≤ A0 * X := by
        have hA0X : A0 * X = (2 * lam / sigma ^ 2) * X + (1 / sigma ^ 2) * X := by
          rw [hA0_eq]
          ring
        linarith [hTerm1, hTerm2, hA0X]
      have hmarginX : A0 * X ≤ ((1 - eta) * M - 1) * X := by
        have hm0 : A0 ≤ (1 - eta) * M - 1 := by linarith [hA0_le]
        exact mul_le_mul_of_nonneg_right hm0 hX_nonneg
      have hmarginY : A1 * Y ≤ ((1 - eta) * M - 1) * Y := by
        have hm1 : A1 ≤ (1 - eta) * M - 1 := by linarith [hA1_le]
        exact mul_le_mul_of_nonneg_right hm1 hY_nonneg
      have hYeq : A1 * (n : ℝ) * (eps n) ^ 2 = A1 * Y := by dsimp [Y]; ring
      have hcxy : (1 - eta) * M * ((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2) =
          (1 - eta) * M * (X + Y) := by dsimp [X, Y]
      have htotal : A0 * X + A1 * Y ≤ (1 - eta) * M * (X + Y) - (X + Y) := by
        nlinarith [hmarginX, hmarginY]
      dsimp [Bexp]
      rw [hYeq, hcxy]
      nlinarith [hTermSum, htotal]
    have hFacFinal : Fac * ENNReal.ofReal (Real.exp Bexp) ≤
        ENNReal.ofReal (Real.exp (-(X + Y))) := by
      rw [hFacEq]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr hExpLe
    have hXY : X + Y = (m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2 := by
      dsimp [X, Y]
    calc
      (∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
          ≤ Fac * Rint + cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ := hAdvClean
      _ ≤ Fac * ENNReal.ofReal (Real.exp Bexp) +
            cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ :=
            add_le_add hFacMul_le le_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-(X + Y))) +
            cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ :=
            add_le_add hFacFinal le_rfl
      _ = ENNReal.ofReal (Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) +
            cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ := by rw [hXY]
  have hSupBound : ∀ᶠ n : ℕ in atTop,
      (⨆ T : Adversary d n (m n) ΩU,
        ∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
      ≤ ENNReal.ofReal (Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) +
        cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ := by
    filter_upwards [hPointwiseT] with n hPT
    exact iSup_le (fun T => hPT T)
  have h_exp_n_eps_tendsto : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (eps n) ^ 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ) * (eps n) ^ 2)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp heps_scale
    exact Real.tendsto_exp_atBot.comp hneg
  have h_exp_sum_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall (fun n : ℕ => (Real.exp_pos _).le)) ?_
      h_exp_n_eps_tendsto
    filter_upwards with n
    apply Real.exp_le_exp.mpr
    have hm_nonneg : 0 ≤ (m n : ℝ) := by positivity
    have htau2 : 0 ≤ (tau n) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ (m n : ℝ) * (tau n) ^ 2 := mul_nonneg hm_nonneg htau2
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)) +
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ).toReal) atTop (𝓝 0) := by
    simpa using h_exp_sum_tendsto.add hA_compl_tendsto
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (⨆ T : Adversary d n (m n) ΩU,
        ∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1).toReal := by
    filter_upwards with n
    exact ENNReal.toReal_nonneg
  have hle : ∀ᶠ n : ℕ in atTop,
      (⨆ T : Adversary d n (m n) ΩU,
        ∫⁻ data : SampleSpace d n,
          generalizedPosterior (n := n) F prior lam (tau n) sigma data (Bad n) ∂
            contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1).toReal
      ≤ Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2)) +
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ).toReal := by
    filter_upwards [hSupBound] with n hB
    haveI : IsProbabilityMeasure (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      infer_instance
    have h1 : ENNReal.ofReal (Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have h2 : cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ ≠ ⊤ :=
      measure_ne_top _ _
    have htop : ENNReal.ofReal (Real.exp (-((m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2))) +
        cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aset n)ᶜ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h1, h2⟩
    have h := ENNReal.toReal_mono htop hB
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at h
    exact h
  exact squeeze_zero' hnonneg hle hlim
  /- @proof-region region.root.2822cfc2797e end -/

end

end Statlib.Imported

-- Paper root revision 0f7ebb16-6369-411a-8348-67e014d223bf

