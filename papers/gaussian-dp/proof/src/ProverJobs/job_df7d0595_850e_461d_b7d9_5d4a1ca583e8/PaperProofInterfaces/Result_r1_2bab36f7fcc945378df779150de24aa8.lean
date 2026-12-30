import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ExternalNodes.Node_13360b83451cafccdc65
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

theorem paper_fb3895549f964f7a9bc1e0f0c3059920
    {n : ℕ} (hn : 0 < n)
    {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (P Q : (i : Fin n) → Measure (α i))
    (hP : ∀ i, IsProbabilityMeasure (P i))
    (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ (i : Fin n) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → f i a = tradeOff (P i) (Q i) a)
    (hsym : ∀ i, IsSymmetricTradeOff.{u} (f i))
    (hk3 : ∀ i, kappa3 (f i) < (⊤ : ℝ≥0∞))
    (hvar : 0 < varianceTerm f)
    (hgamma : gammaParam f < (1 / 2 : ℝ)) :
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      gaussianTradeOffExt (muParam f) (α + gammaParam f) - gammaParam f
          ≤ tradeOff (Measure.pi P) (Measure.pi Q) α ∧
        tradeOff (Measure.pi P) (Measure.pi Q) α
          ≤ gaussianTradeOffExt (muParam f) (α - gammaParam f) + gammaParam f
:= by
  /- @proof-region region.root.86c8e29d087c begin -/
  intro α hα
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Qc : Fin n → Measure ℝ := fun i =>
    U.withDensity (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))
  let P0 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => U)
  let P1 : Measure (Fin n → ℝ) := Measure.pi (fun i : Fin n => Qc i)
  let L : Fin n → (Fin n → ℝ) → ℝ :=
    fun i x => Real.log (-deriv (f i) (1 - x i))
  let Ts : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, L i x
  let Ksum : ℝ := ∑ i : Fin n, (kl (f i)).toReal
  let Bsum : ℝ := ∑ i : Fin n, (barKappa3 (f i)).toReal
  let s : ℝ := Real.sqrt (varianceTerm f)
  let μc : ℝ := 2 * Ksum / s
  let γ : ℝ := gammaParam f
  have hcan := canonical_loglr_moments_fd7731f9 hn f hsym hk3 hvar
  dsimp only at hcan
  rcases hcan with
    ⟨hUprob, hQprob, hReq, hIndep0, hIndep1, hmeas,
      hL1_0, hL1_1, hL2_0, hL2_1, hL3_0, hL3_1,
      hLcp0, hLcm0, hLcp1, hLcm1,
      hmean0, hmean1, hvar0, hvar1, hthird0, hthird1,
      hTmean0, hTmean1, hTvar0, hTvar1, hthirdSum0, hthirdSum1⟩
  have hprod :=
    product_tradeoff_factor_invariance_ff5be573 hn P Q
      (fun _ : Fin n => U) Qc hP hQ (fun _ : Fin n => hUprob) hQprob
      (by
        intro i a ha
        rw [← hf i a ha]
        exact (hReq i a ha).symm)
  have hprodα :
      tradeOff (Measure.pi P) (Measure.pi Q) α = tradeOff P0 P1 α :=
    hprod α hα
  have hKl1 : l1Norm (klVec f) = Ksum := by
    simp [l1Norm, klVec, Ksum, abs_of_nonneg ENNReal.toReal_nonneg]
  have hBnorm : l1Norm (barKappa3Vec f) = ∑ i : Fin n, barKappa3Vec f i := by
    simp [l1Norm, barKappa3Vec, abs_of_nonneg ENNReal.toReal_nonneg]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvar
  let σ : Fin n → ℝ := fun i => kappa2Vec f i - (klVec f i) ^ 2
  have hκ2abs : l1Norm (kappa2Vec f) = ∑ i : Fin n, kappa2Vec f i := by
    simp [l1Norm, kappa2Vec, abs_of_nonneg ENNReal.toReal_nonneg]
  have hklsq : (l2Norm (klVec f)) ^ 2 = ∑ i : Fin n, (klVec f i) ^ 2 := by
    rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg (by intro i _; positivity))]
  have hσsum : (∑ i : Fin n, σ i) = varianceTerm f := by
    rw [varianceTerm, hκ2abs, hklsq, ← Finset.sum_sub_distrib]
  have hσexpr :
      (∑ i : Fin n, kappa2Vec f i - ∑ i : Fin n, (klVec f i) ^ 2) =
        varianceTerm f := by
    rw [← hσsum]
    exact (Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun i : Fin n => kappa2Vec f i)
      (g := fun i : Fin n => (klVec f i) ^ 2)).symm
  have hσnonneg : ∀ i : Fin n, 0 ≤ σ i := by
    intro i
    change 0 ≤ kappa2Vec f i - (klVec f i) ^ 2
    rw [← hvar0 i]
    exact ProbabilityTheory.variance_nonneg _ _
  have hσpos : 0 < ∑ i : Fin n, σ i := by
    rw [hσsum]
    exact hvar
  have hvarInt0 : ∀ i : Fin n,
      ∫ x, (L i x - (-klVec f i)) ^ 2 ∂P0 = σ i := by
    intro i
    change ∫ x, (L i x - (-klVec f i)) ^ 2 ∂P0 =
      kappa2Vec f i - (klVec f i) ^ 2
    rw [← hvar0 i,
      ProbabilityTheory.variance_eq_integral (hmeas i).aemeasurable]
    dsimp only [L]
    rw [hmean0 i]
  have hvarInt1 : ∀ i : Fin n,
      ∫ x, (L i x - klVec f i) ^ 2 ∂P1 = σ i := by
    intro i
    change ∫ x, (L i x - klVec f i) ^ 2 ∂P1 =
      kappa2Vec f i - (klVec f i) ^ 2
    rw [← hvar1 i,
      ProbabilityTheory.variance_eq_integral (hmeas i).aemeasurable]
    dsimp only [L]
    rw [hmean1 i]
  have hL2c0 : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ => (L i x - (-klVec f i)) ^ 2) P0 := by
    intro i
    have hsum : Integrable (fun x : Fin n → ℝ =>
        (L i x) ^ 2 + (2 * klVec f i) * L i x + (klVec f i) ^ 2) P0 :=
      ((hL2_0 i).add ((hL1_0 i).const_mul (2 * klVec f i))).add
        (integrable_const _)
    convert hsum using 1
    funext x
    ring
  have hL2c1 : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ => (L i x - klVec f i) ^ 2) P1 := by
    intro i
    have hsum : Integrable (fun x : Fin n → ℝ =>
        (L i x) ^ 2 + (-2 * klVec f i) * L i x + (klVec f i) ^ 2) P1 :=
      ((hL2_1 i).add ((hL1_1 i).const_mul (-2 * klVec f i))).add
        (integrable_const _)
    convert hsum using 1
    funext x
    ring
  haveI : IsProbabilityMeasure U := hUprob
  haveI : ∀ i : Fin n, IsProbabilityMeasure (Qc i) := hQprob
  haveI : IsProbabilityMeasure P0 := by
    dsimp [P0]
    infer_instance
  haveI : IsProbabilityMeasure P1 := by
    dsimp [P1]
    infer_instance
  have hBE0 :=
    _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ExternalRevision_eed91f06546a497083732f4e63311c80e29418f32a2f28c15d1d42ea03f12910.citation
      P0 hn L hmeas hIndep0 (fun i : Fin n => -klVec f i) hmean0 σ hσnonneg
      hvarInt0 hL1_0 hL2c0
      (by intro i; simpa only [P0, U, L, sub_neg_eq_add] using hLcp0 i)
      (barKappa3Vec f)
      (by intro i; simpa only [P0, U, L, sub_neg_eq_add] using hthird0 i) hσpos
  have hBE1 :=
    _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ExternalRevision_eed91f06546a497083732f4e63311c80e29418f32a2f28c15d1d42ea03f12910.citation
      P1 hn L hmeas hIndep1 (fun i : Fin n => klVec f i) hmean1 σ hσnonneg
      hvarInt1 hL1_1 hL2c1
      (by intro i; simpa only [P1, Qc, U, L] using hLcm1 i)
      (barKappa3Vec f)
      (by intro i; simpa only [P1, Qc, U, L] using hthird1 i) hσpos
  let F : ℝ → ℝ := fun x =>
    P0.real {ω : Fin n → ℝ | (Ts ω + Ksum) / s ≤ x}
  let G : ℝ → ℝ := fun x =>
    P1.real {ω : Fin n → ℝ | (Ts ω - Ksum) / s ≤ x}
  have hBE0' : ∀ x : ℝ,
      |F x - (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real (Set.Iic x)| ≤ γ := by
    intro x
    have hx := hBE0 x
    rw [hσsum] at hx
    simpa [F, Ts, Ksum, klVec, s, hBnorm, γ, gammaParam,
      Finset.sum_neg_distrib] using hx
  have hBE1' : ∀ x : ℝ,
      |G x - (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real (Set.Iic x)| ≤ γ := by
    intro x
    have hx := hBE1 x
    rw [hσsum] at hx
    simpa [G, Ts, Ksum, klVec, s, hBnorm, γ, gammaParam] using hx
  let Φ : ℝ → ℝ :=
    Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
  have hcdf_eq :
      (ProbabilityTheory.cdf
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) : ℝ → ℝ) = Φ := by
    funext x
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
    haveI : IsProbabilityMeasure μ0 := by infer_instance
    have hlim0 := ProbabilityTheory.tendsto_cdf_atBot μ0
    have hmeasure :
        μ0 (Set.Iic x) =
          ENNReal.ofReal ((ProbabilityTheory.cdf μ0 : ℝ → ℝ) x) := by
      have h0 := StieltjesFunction.measure_Iic (ProbabilityTheory.cdf μ0) hlim0 x
      rw [ProbabilityTheory.measure_cdf μ0] at h0
      simpa using h0
    have hto := congrArg ENNReal.toReal hmeasure
    have hnonneg : 0 ≤ (ProbabilityTheory.cdf μ0 : ℝ → ℝ) x :=
      ProbabilityTheory.cdf_nonneg μ0 x
    simpa [Φ, hnonneg] using hto.symm
  have hPhiReal : ∀ x : ℝ,
      (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real (Set.Iic x) = Φ x := by
    intro x
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
    haveI : IsProbabilityMeasure μ0 := by infer_instance
    have hlim0 := ProbabilityTheory.tendsto_cdf_atBot μ0
    have hmeasure :
        μ0 (Set.Iic x) =
          ENNReal.ofReal ((ProbabilityTheory.cdf μ0 : ℝ → ℝ) x) := by
      have h0 := StieltjesFunction.measure_Iic (ProbabilityTheory.cdf μ0) hlim0 x
      rw [ProbabilityTheory.measure_cdf μ0] at h0
      simpa using h0
    have hto := congrArg ENNReal.toReal hmeasure
    have hnonneg : 0 ≤ (ProbabilityTheory.cdf μ0 : ℝ → ℝ) x :=
      ProbabilityTheory.cdf_nonneg μ0 x
    have hΦnonneg : 0 ≤ Φ x := by
      rw [← hcdf_eq]
      exact hnonneg
    simpa [μ0, Measure.real, hcdf_eq, hΦnonneg] using hto
  have hΦ_nonneg : ∀ x : ℝ, 0 ≤ Φ x := by
    intro x
    rw [← hcdf_eq]
    exact ProbabilityTheory.cdf_nonneg _ x
  have hΦ_le_one : ∀ x : ℝ, Φ x ≤ 1 := by
    intro x
    have h := MeasureTheory.measureReal_mono
      (μ := ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (s₁ := Set.Iic x) (s₂ := Set.univ) (Set.subset_univ _)
      (MeasureTheory.measure_ne_top _ _)
    simpa [Measure.real, hPhiReal] using h
  have hΦcont : Continuous Φ := by
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
    haveI : IsProbabilityMeasure μ0 := by infer_instance
    have hc : Continuous (fun x => (ProbabilityTheory.cdf μ0 : ℝ → ℝ) x) :=
      Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms μ0
        (by infer_instance)
        (ProbabilityTheory.noAtoms_gaussianReal (v := (1 : NNReal)) one_ne_zero)
    rw [hcdf_eq] at hc
    exact hc
  have hBE0'' : ∀ x : ℝ, |F x - Φ x| ≤ γ := by
    intro x
    rw [← hPhiReal x]
    exact hBE0' x
  have hBE1'' : ∀ x : ℝ, |G x - Φ x| ≤ γ := by
    intro x
    rw [← hPhiReal x]
    exact hBE1' x
  have hFmono : Monotone F := by
    intro x y hxy
    dsimp [F]
    exact MeasureTheory.measureReal_mono
      (fun ω hω => le_trans hω hxy) (MeasureTheory.measure_ne_top P0 _)
  have hGmono : Monotone G := by
    intro x y hxy
    dsimp [G]
    exact MeasureTheory.measureReal_mono
      (fun ω hω => le_trans hω hxy) (MeasureTheory.measure_ne_top P1 _)
  have hGaussPos : ∀ {a b : ℝ}, a < b →
      0 < (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) (Set.Ioc a b) := by
    intro a b hab
    have hcont_pdf :
        Continuous (ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal)) := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have hmeasg : Measurable
        (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : NNReal)) := by
      unfold ProbabilityTheory.gaussianPDF
      exact ENNReal.measurable_ofReal.comp hcont_pdf.measurable
    have hsupport :
        Function.support
          (ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : NNReal)) = Set.univ := by
      ext x
      simp [ProbabilityTheory.gaussianPDF,
        ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero]
    rw [ProbabilityTheory.gaussianReal_apply (0 : ℝ) (v := (1 : NNReal)) one_ne_zero]
    change 0 < ∫⁻ x, ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : NNReal) x
      ∂(volume.restrict (Set.Ioc a b))
    rw [MeasureTheory.lintegral_pos_iff_support hmeasg, hsupport]
    simpa using hab
  have hΦstrict : StrictMono Φ := by
    intro a b hab
    have hpos : 0 < (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) (Set.Ioc a b) :=
      hGaussPos hab
    have hIic_union : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
      ext x
      constructor
      · intro hx
        by_cases hxa : x ≤ a
        · left
          exact hxa
        · right
          exact ⟨lt_of_not_ge hxa, hx⟩
      · rintro (hx | hx)
        · exact le_trans hx (le_of_lt hab)
        · exact hx.2
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
      rw [Set.disjoint_iff]
      intro x hx
      exact (not_lt_of_ge hx.1) hx.2.1
    have hreal_add :
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real
            (Set.Iic a ∪ Set.Ioc a b) =
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real (Set.Iic a) +
            (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real (Set.Ioc a b) :=
      MeasureTheory.measureReal_union hdisj measurableSet_Ioc
    have hreal_pos :
        0 < (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real (Set.Ioc a b) := by
      rw [MeasureTheory.Measure.real]
      exact ENNReal.toReal_pos hpos.ne' (MeasureTheory.measure_ne_top _ _)
    have hphi_eq :
        Φ b = Φ a + (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real (Set.Ioc a b) := by
      rw [← hPhiReal b, ← hPhiReal a, ← hreal_add, hIic_union]
    linarith
  have hleft_bound : ∀ (H : ℝ → ℝ), Monotone H →
      (∀ x : ℝ, |H x - Φ x| ≤ γ) → ∀ t : ℝ,
        |Function.leftLim H t - Φ t| ≤ γ := by
    intro H hHmono hH t
    have hHlim := hHmono.tendsto_leftLim t
    have hΦlim : Tendsto Φ (𝓝[<] t) (𝓝 (Φ t)) :=
      hΦcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x => |H x - Φ x|) (𝓝[<] t)
        (𝓝 (|Function.leftLim H t - Φ t|)) :=
      (hHlim.sub hΦlim).abs
    exact le_of_tendsto hlim (Filter.Eventually.of_forall (fun x => hH x))
  have hFleft_bound : ∀ t : ℝ, |Function.leftLim F t - Φ t| ≤ γ :=
    fun t => hleft_bound F hFmono hBE0'' t
  have hGleft_bound : ∀ t : ℝ, |Function.leftLim G t - Φ t| ≤ γ :=
    fun t => hleft_bound G hGmono hBE1'' t
  have hΦbot : Tendsto Φ atBot (𝓝 0) := by
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
    haveI : IsProbabilityMeasure μ0 := by infer_instance
    have hbot := ProbabilityTheory.tendsto_cdf_atBot μ0
    rw [hcdf_eq] at hbot
    exact hbot
  have hΦtop : Tendsto Φ atTop (𝓝 1) := by
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
    haveI : IsProbabilityMeasure μ0 := by infer_instance
    have hμtop :
        Tendsto (fun x => μ0 (Set.Iic x)) atTop (𝓝 (1 : ENNReal)) := by
      simpa using MeasureTheory.tendsto_measure_Iic_atTop μ0
    have hto :
        Tendsto ENNReal.toReal (𝓝 (1 : ENNReal)) (𝓝 (1 : ℝ)) := by
      simpa using ENNReal.tendsto_toReal (a := (1 : ENNReal)) (by simp)
    have hreal_tend := hto.comp hμtop
    simpa [Measure.real, hPhiReal] using hreal_tend
  have hΦmem : ∀ u : ℝ, 0 < u → u < 1 → u ∈ Set.range Φ := by
    intro u hu0 hu1
    obtain ⟨b, hb⟩ := (hΦtop.eventually (Ioi_mem_nhds hu1)).exists
    obtain ⟨a, ha⟩ := (hΦbot.eventually (Iio_mem_nhds hu0)).exists
    exact intermediate_value_univ a b hΦcont ⟨by linarith, by linarith⟩
  have hΦinv : ∀ u : ℝ, 0 < u → u < 1 →
      Φ (Function.invFun Φ u) = u := by
    intro u hu0 hu1
    exact Function.invFun_eq (hΦmem u hu0 hu1)
  have hle_of_Φ_le : ∀ {t u : ℝ}, 0 < u → u < 1 → Φ t ≤ u →
      t ≤ Function.invFun Φ u := by
    intro t u hu0 hu1 hle
    have hinv := hΦinv u hu0 hu1
    by_contra hnot
    have hx : Function.invFun Φ u < t := lt_of_not_ge hnot
    have hlt := hΦstrict hx
    rw [hinv] at hlt
    exact (not_lt_of_ge hle) hlt
  have hge_of_Φ_ge : ∀ {t v : ℝ}, 0 < v → v < 1 → v ≤ Φ t →
      Function.invFun Φ v ≤ t := by
    intro t v hv0 hv1 hle
    have hinv := hΦinv v hv0 hv1
    by_contra hnot
    have hx : t < Function.invFun Φ v := lt_of_not_ge hnot
    have hlt := hΦstrict hx
    rw [hinv] at hlt
    exact (not_lt_of_ge hle) hlt
  have hγ_nonneg : 0 ≤ γ := by
    have hBg : 0 ≤ l1Norm (barKappa3Vec f) := by
      dsimp [l1Norm]
      positivity
    have hdenpos : 0 < (varianceTerm f) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hvar _
    dsimp [γ, gammaParam]
    exact div_nonneg (mul_nonneg (by norm_num) hBg) hdenpos.le
  have hμc_eq : μc = muParam f := by
    simp [μc, muParam, s, hKl1]
  have hμc_nonneg : 0 ≤ μc := by
    rw [hμc_eq]
    dsimp [muParam]
    have hl1 : 0 ≤ l1Norm (klVec f) := by
      dsimp [l1Norm]
      positivity
    have hsqrt : 0 < Real.sqrt (varianceTerm f) := Real.sqrt_pos.mpr hvar
    positivity
  have hμparam_nonneg : 0 ≤ muParam f := by
    rw [← hμc_eq]
    exact hμc_nonneg
  have hgauss := gaussian_tradeoff_closed_form_7d78e77e (muParam f) hμparam_nonneg
  have hG_le_one : ∀ x : ℝ, G x ≤ 1 := by
    intro x
    dsimp [G]
    have h := MeasureTheory.measureReal_mono
      (μ := P1) (s₁ := {ω : Fin n → ℝ | (Ts ω - Ksum) / s ≤ x})
      (s₂ := Set.univ) (Set.subset_univ _) (MeasureTheory.measure_ne_top P1 _)
    simpa [Measure.real] using h
  have hGleft_nonneg : ∀ y : ℝ, 0 ≤ Function.leftLim G y := by
    intro y
    have hlim := hGmono.tendsto_leftLim y
    have hneglim :
        Tendsto (fun x => -G x) (𝓝[<] y) (𝓝 (-Function.leftLim G y)) :=
      hlim.neg
    have hle : -Function.leftLim G y ≤ 0 :=
      le_of_tendsto hneglim (Filter.Eventually.of_forall (fun x =>
        neg_nonpos.mpr (MeasureTheory.measureReal_nonneg (μ := P1))))
    linarith
  have hIntP1_le_one : ∀ (φ : (Fin n → ℝ) → ℝ), Measurable φ →
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) → ∫ ω, φ ω ∂P1 ≤ 1 := by
    intro φ hφ hbound
    have hnonneg : 0 ≤ᶠ[ae P1] φ :=
      Filter.Eventually.of_forall (fun ω => (hbound ω).1)
    have hle : φ ≤ᶠ[ae P1] (fun _ : Fin n → ℝ => (1 : ℝ)) :=
      Filter.Eventually.of_forall (fun ω => (hbound ω).2)
    have h := MeasureTheory.integral_mono_of_nonneg hnonneg
      (integrable_const (1 : ℝ)) hle
    simpa using h
  have hTrade_one : tradeOff P0 P1 1 = 0 := by
    have hlower : 0 ≤ tradeOff P0 P1 1 := by
      rw [tradeOff]
      refine le_csInf ?hne ?hlower
      · refine ⟨1, fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω
          norm_num
        · simp
        · simp
      · rintro y ⟨φ, hφ, hbound, hP, hy⟩
        subst hy
        have hQ := hIntP1_le_one φ hφ hbound
        linarith
    have hupper : tradeOff P0 P1 1 ≤ 0 := by
      rw [tradeOff]
      have hmem :
          0 ∈ {y : ℝ | ∃ φ : (Fin n → ℝ) → ℝ, Measurable φ ∧
            (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
              (∫ ω, φ ω ∂P0) ≤ 1 ∧ y = 1 - ∫ ω, φ ω ∂P1} := by
        refine ⟨fun _ => 1, measurable_const, ?_, ?_, ?_⟩
        · intro ω
          norm_num
        · simp
        · simp
      have hbdd : BddBelow
          {y : ℝ | ∃ φ : (Fin n → ℝ) → ℝ, Measurable φ ∧
            (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
              (∫ ω, φ ω ∂P0) ≤ 1 ∧ y = 1 - ∫ ω, φ ω ∂P1} := by
        refine ⟨0, ?_⟩
        rintro y ⟨φ, hφ, hbound, hP, hy⟩
        subst hy
        have hQ := hIntP1_le_one φ hφ hbound
        linarith
      exact csInf_le hbdd hmem
    exact le_antisymm hupper hlower
  have hTrade_zero : tradeOff P0 P1 0 = 1 := by
    have hQac : ∀ i : Fin n, Qc i ≪ U := by
      intro i
      exact MeasureTheory.withDensity_absolutelyContinuous U _
    have hmap_withDensity :
        ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
          (e : α ≃ᵐ β) (μ : Measure α) {g : β → ENNReal},
          Measurable g →
          Measure.map e (μ.withDensity (fun x => g (e x))) =
            (Measure.map e μ).withDensity g := by
      intro α β _ _ e μ g hg
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply e.measurable hs,
        MeasureTheory.withDensity_apply _ (e.measurable hs),
        MeasureTheory.withDensity_apply _ hs]
      have hmp : MeasurePreserving e μ (Measure.map e μ) :=
        ⟨e.measurable, rfl⟩
      calc
        (∫⁻ x in e ⁻¹' s, g (e x) ∂μ)
            = ∫⁻ x, (e ⁻¹' s).indicator (fun x => g (e x)) x ∂μ := by
                rw [lintegral_indicator (e.measurable hs)]
        _ = ∫⁻ x, (s.indicator g) (e x) ∂μ := by
                apply lintegral_congr
                intro x
                by_cases hx : e x ∈ s <;> simp [Set.indicator, hx]
        _ = ∫⁻ y, s.indicator g y ∂Measure.map e μ :=
                hmp.lintegral_comp (hg.indicator hs)
        _ = ∫⁻ y in s, g y ∂Measure.map e μ := by
                rw [lintegral_indicator hs]
    have hmap_cancel :
        ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
          (e : α ≃ᵐ β) (μ : Measure α),
          Measure.map e.symm (Measure.map e μ) = μ := by
      intro α β _ _ e μ
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    have hDensMeas : ∀ i : Fin n, Measurable
        (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x))) := by
      intro i
      have hder : Measurable (deriv (f i)) := measurable_deriv (f i)
      have href : Measurable (fun x : ℝ => 1 - x) :=
        measurable_const.sub measurable_id
      exact ENNReal.measurable_ofReal.comp ((hder.comp href).neg)
    have hpi_dens : ∀ (m : ℕ) (ν : Fin m → Measure ℝ)
        (g : Fin m → ℝ → ENNReal),
        (∀ i, Measurable (g i)) →
        (∀ i, SigmaFinite (ν i)) →
        (∀ i, SigmaFinite ((ν i).withDensity (g i))) →
        Measure.pi (fun i => (ν i).withDensity (g i)) =
          (Measure.pi ν).withDensity (fun x => ∏ i, g i (x i)) := by
      intro m
      induction m with
      | zero =>
          intro ν g hg hνsf hμsf
          have hfun : (fun i : Fin 0 => (ν i).withDensity (g i)) = ν := by
            funext i
            exact Fin.elim0 i
          rw [hfun]
          have hone :
              (fun x : Fin 0 → ℝ => ∏ i : Fin 0, g i (x i)) = fun _ => 1 := by
            funext x
            simp
          rw [hone]
          simp
      | succ m ih =>
          intro ν g hg hνsf hμsf
          let e := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
          let tailν : Fin m → Measure ℝ :=
            fun j => ν ((0 : Fin (m + 1)).succAbove j)
          let tailg : Fin m → ℝ → ENNReal :=
            fun j => g ((0 : Fin (m + 1)).succAbove j)
          have htail_eq := ih tailν tailg (fun j => hg _)
            (fun j => hνsf _) (fun j => hμsf _)
          let Gtail : (Fin m → ℝ) → ENNReal :=
            fun y => ∏ j, tailg j (y j)
          let G : ℝ × (Fin m → ℝ) → ENNReal :=
            fun z => g 0 z.1 * Gtail z.2
          have hGtail_meas : Measurable Gtail := by
            dsimp [Gtail, tailg]
            measurability
          have hG : Measurable G := by
            dsimp [G]
            exact ((hg 0).comp measurable_fst).mul (hGtail_meas.comp measurable_snd)
          have he : ∀ y : Fin (m + 1) → ℝ,
              e y = (y 0, fun j : Fin m => y j.succ) := by
            intro y
            dsimp [e]
            congr 1
          have hF_eq :
              (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i)) =
                fun x => G (e x) := by
            funext x
            rw [Fin.prod_univ_succAbove
              (fun i : Fin (m + 1) => g i (x i)) 0]
            dsimp [G, Gtail, tailg]
            rw [he x]
          haveI : ∀ i : Fin (m + 1), SigmaFinite ((ν i).withDensity (g i)) := hμsf
          haveI : ∀ i : Fin (m + 1), SigmaFinite (ν i) := hνsf
          have hmapL :
              Measure.map e (Measure.pi (fun i => (ν i).withDensity (g i))) =
                ((ν 0).withDensity (g 0)).prod
                  ((Measure.pi tailν).withDensity Gtail) := by
            rw [(measurePreserving_piFinSuccAbove
              (fun i : Fin (m + 1) => (ν i).withDensity (g i)) 0).map_eq]
            dsimp [tailν, tailg]
            congr 1
          have hmapR :
              Measure.map e ((Measure.pi ν).withDensity
                  (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i))) =
                ((ν 0).prod (Measure.pi tailν)).withDensity G := by
            rw [hF_eq]
            rw [hmap_withDensity e (Measure.pi ν) hG]
            rw [(measurePreserving_piFinSuccAbove ν 0).map_eq]
          have hprod_eq :
              ((ν 0).withDensity (g 0)).prod
                  ((Measure.pi tailν).withDensity Gtail) =
                ((ν 0).prod (Measure.pi tailν)).withDensity G := by
            rw [MeasureTheory.prod_withDensity (hg 0) hGtail_meas]
          have hmap_same :
              Measure.map e (Measure.pi (fun i => (ν i).withDensity (g i))) =
                Measure.map e ((Measure.pi ν).withDensity
                  (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i))) := by
            rw [hmapL, hprod_eq, hmapR]
          have hcancel := congrArg (Measure.map e.symm) hmap_same
          rw [hmap_cancel e, hmap_cancel e] at hcancel
          exact hcancel
    have hQc_sf : ∀ i : Fin n, SigmaFinite (Qc i) := by
      intro i
      infer_instance
    have hUsf : ∀ _ : Fin n, SigmaFinite U := by
      intro _
      infer_instance
    have hP1_dens := hpi_dens n (fun _ : Fin n => U)
      (fun i x => ENNReal.ofReal (-deriv (f i) (1 - x)))
      hDensMeas hUsf hQc_sf
    have hP1_eq : P1 = P0.withDensity (fun x : Fin n → ℝ =>
        ∏ i : Fin n, ENNReal.ofReal (-deriv (f i) (1 - x i))) :=
      hP1_dens
    have hP1_ac : P1 ≪ P0 := by
      rw [hP1_eq]
      exact MeasureTheory.withDensity_absolutelyContinuous P0 _
    let S0 : Set ℝ :=
      {y : ℝ | ∃ φ : (Fin n → ℝ) → ℝ, Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P0) ≤ 0 ∧ y = 1 - ∫ ω, φ ω ∂P1}
    have hmem1 : (1 : ℝ) ∈ S0 := by
      refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro ω
        norm_num
      · simp
      · simp
    have hge : ∀ y ∈ S0, 1 ≤ y := by
      rintro y ⟨φ, hφ, hbound, hPnonpos, hy⟩
      subst hy
      have hPnonneg : 0 ≤ ∫ ω, φ ω ∂P0 :=
        MeasureTheory.integral_nonneg (fun ω => (hbound ω).1)
      have hPzero : ∫ ω, φ ω ∂P0 = 0 := le_antisymm hPnonpos hPnonneg
      have hφ_int : Integrable φ P0 :=
        MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable (1 : ℝ)
          (Filter.Eventually.of_forall (fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
            exact (hbound ω).2))
      have hφzero0 : φ =ᶠ[ae P0] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall (fun ω => (hbound ω).1)) hφ_int).mp hPzero
      have hφzero1 : φ =ᶠ[ae P1] 0 := hP1_ac.ae_eq hφzero0
      have hP1zero : ∫ ω, φ ω ∂P1 = 0 := by
        rw [MeasureTheory.integral_congr_ae hφzero1]
        simp
      linarith
    have hlower : 1 ≤ tradeOff P0 P1 0 := by
      rw [tradeOff]
      exact le_csInf ⟨1, hmem1⟩ hge
    have hupper : tradeOff P0 P1 0 ≤ 1 := by
      rw [tradeOff]
      exact csInf_le ⟨1, hge⟩ hmem1
    exact le_antisymm hupper hlower
  rw [hprodα]
  by_cases hα0 : α = 0
  · subst α
    rw [hTrade_zero, zero_add]
    constructor
    · have hExt_gamma_le_one :
          gaussianTradeOffExt (muParam f) γ ≤ 1 := by
        by_cases hγpos : 0 < γ
        · have hγlt : γ < 1 := by linarith
          have hExt_eq :
              gaussianTradeOffExt (muParam f) γ =
                gaussianTradeOff (muParam f) γ := by
            simp [gaussianTradeOffExt, not_lt_of_ge hγpos.le,
              not_lt_of_ge hγlt.le]
          have hGauss_val :
              gaussianTradeOff (muParam f) γ =
                Φ (Function.invFun Φ (1 - γ) - muParam f) :=
            hgauss.1 γ hγpos hγlt
          rw [hExt_eq, hGauss_val]
          exact hΦ_le_one _
        · have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hγpos) hγ_nonneg
          rw [hγ0]
          have h00 : ¬ (0 : ℝ) < 0 := by norm_num
          have h10 : ¬ (1 : ℝ) < 0 := by norm_num
          simp only [gaussianTradeOffExt, h00, h10, if_false]
          have hzero : gaussianTradeOff (muParam f) 0 = 1 := hgauss.2.1
          rw [hzero]
      linarith
    · by_cases hγpos : 0 < γ
      · have hneg : 0 - γ < 0 := by linarith
        have hnot : ¬ 1 < 0 - γ := by linarith
        have hExt_neg : gaussianTradeOffExt (muParam f) (0 - γ) = 1 := by
          rw [gaussianTradeOffExt, if_pos hneg]
        rw [hExt_neg]
        linarith
      · have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hγpos) hγ_nonneg
        change 1 ≤ gaussianTradeOffExt (muParam f) (0 - γ) + γ
        rw [hγ0, sub_zero, add_zero]
        have h00 : ¬ (0 : ℝ) < 0 := by norm_num
        have h10 : ¬ (1 : ℝ) < 0 := by norm_num
        simp only [gaussianTradeOffExt, h00, h10, if_false]
        have hzero : gaussianTradeOff (muParam f) 0 = 1 := hgauss.2.1
        rw [hzero]
  · by_cases hα1 : α = 1
    · subst α
      rw [hTrade_one]
      constructor
      · have hExt_plus : gaussianTradeOffExt (muParam f) (1 + γ) = 0 := by
          by_cases hγpos : 0 < γ
          · have hgt : 1 < 1 + γ := by linarith
            have hnot : ¬ 1 + γ < 0 := by linarith
            simp [gaussianTradeOffExt, hgt, hnot]
          · have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hγpos) hγ_nonneg
            rw [hγ0, add_zero]
            have h10 : ¬ (1 : ℝ) < 0 := by norm_num
            have h11 : ¬ (1 : ℝ) < 1 := by norm_num
            simp [gaussianTradeOffExt, h10, h11]
            exact hgauss.2.2
        rw [hExt_plus]
        linarith
      · have hExt_minus_nonneg :
            0 ≤ gaussianTradeOffExt (muParam f) (1 - γ) := by
          by_cases hγpos : 0 < γ
          · have hβpos : 0 < 1 - γ := by linarith
            have hβlt : 1 - γ < 1 := by linarith
            have hExt_eq :
                gaussianTradeOffExt (muParam f) (1 - γ) =
                  gaussianTradeOff (muParam f) (1 - γ) := by
              simp [gaussianTradeOffExt, not_lt_of_ge hβpos.le,
                not_lt_of_ge hβlt.le]
            have hGauss_val :
                gaussianTradeOff (muParam f) (1 - γ) =
                  Φ (Function.invFun Φ (1 - (1 - γ)) - muParam f) :=
              hgauss.1 (1 - γ) hβpos hβlt
            rw [hExt_eq, hGauss_val]
            exact hΦ_nonneg _
          · have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hγpos) hγ_nonneg
            rw [hγ0, sub_zero]
            have h10 : ¬ (1 : ℝ) < 0 := by norm_num
            have h11 : ¬ (1 : ℝ) < 1 := by norm_num
            simp only [gaussianTradeOffExt, h10, h11, if_false]
            change 0 ≤ tradeOff (ProbabilityTheory.gaussianReal (0 : ℝ) 1)
              (ProbabilityTheory.gaussianReal (muParam f) 1) 1
            rw [hgauss.2.2]
        linarith
    · have hα0lt : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
      have hα1lt : α < 1 := lt_of_le_of_ne hα.2 hα1
      have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0lt, hα1lt⟩
      have hnp := neyman_pearson_cdf_brackets_a91add3a hn f hsym hk3 hvar α hαIoo
      dsimp only at hnp
      rcases hnp with ⟨t, p, hp, hFleft_le, hF_le, hGleft_le, hGle⟩
      have hPhi_upper : Φ t ≤ 1 - α + γ := by
        have hb := (abs_le.mp (hFleft_bound t)).1
        linarith
      have hPhi_lower : 1 - α - γ ≤ Φ t := by
        have hb := (abs_le.mp (hBE0'' t)).2
        linarith
      have hTrade_le_phi : tradeOff P0 P1 α ≤ Φ (t - μc) + γ := by
        have hb := (abs_le.mp (hBE1'' (t - μc))).2
        linarith
      have hTrade_ge_phi : Φ (t - μc) - γ ≤ tradeOff P0 P1 α := by
        have hb := (abs_le.mp (hGleft_bound (t - μc))).1
        linarith
      have hTrade_nonneg : 0 ≤ tradeOff P0 P1 α :=
        le_trans (hGleft_nonneg (t - μc)) hGleft_le
      have hTrade_le_one : tradeOff P0 P1 α ≤ 1 :=
        le_trans hGle (hG_le_one (t - μc))
      constructor
      · by_cases hβ1 : 1 ≤ α + γ
        · have hExt0 : gaussianTradeOffExt (muParam f) (α + γ) = 0 := by
            by_cases hβgt : 1 < α + γ
            · have hβgt0 : ¬ α + γ < 0 := by linarith
              simp [gaussianTradeOffExt, hβgt, hβgt0]
            · have hβeq : α + γ = 1 := le_antisymm (not_lt.mp hβgt) hβ1
              rw [hβeq]
              have h10 : ¬ (1 : ℝ) < 0 := by norm_num
              have h11 : ¬ (1 : ℝ) < 1 := by norm_num
              simp [gaussianTradeOffExt, h10, h11]
              exact hgauss.2.2
          rw [hExt0]
          linarith
        · have hβlt1 : α + γ < 1 := lt_of_not_ge hβ1
          have hβpos : 0 < α + γ := by linarith
          have hv0 : 0 < 1 - (α + γ) := by linarith
          have hv1 : 1 - (α + γ) < 1 := by linarith
          have hvle : 1 - (α + γ) ≤ Φ t := by linarith
          have hinvle : Function.invFun Φ (1 - (α + γ)) ≤ t :=
            hge_of_Φ_ge hv0 hv1 hvle
          have hsub :
              Function.invFun Φ (1 - (α + γ)) - μc ≤ t - μc :=
            sub_le_sub_right hinvle μc
          have hΦle : Φ (Function.invFun Φ (1 - (α + γ)) - μc) ≤ Φ (t - μc) :=
            hΦstrict.monotone hsub
          have hTrade_ge :
              Φ (Function.invFun Φ (1 - (α + γ)) - muParam f) - γ ≤
                tradeOff P0 P1 α := by
            rw [hμc_eq] at hTrade_ge_phi hΦle
            linarith
          have hExt_eq :
              gaussianTradeOffExt (muParam f) (α + γ) =
                gaussianTradeOff (muParam f) (α + γ) := by
            simp [gaussianTradeOffExt, not_lt_of_ge hβpos.le,
              not_lt_of_ge hβlt1.le]
          have hGauss_val :
              gaussianTradeOff (muParam f) (α + γ) =
                Φ (Function.invFun Φ (1 - (α + γ)) - muParam f) :=
            hgauss.1 (α + γ) hβpos hβlt1
          rw [hExt_eq, hGauss_val]
          exact hTrade_ge
      · by_cases hβpos : 0 < α - γ
        · have hβlt1 : α - γ < 1 := by linarith
          have hu0 : 0 < 1 - (α - γ) := by linarith
          have hu1 : 1 - (α - γ) < 1 := by linarith
          have hule : Φ t ≤ 1 - (α - γ) := by linarith
          have htle : t ≤ Function.invFun Φ (1 - (α - γ)) :=
            hle_of_Φ_le hu0 hu1 hule
          have hsub : t - μc ≤ Function.invFun Φ (1 - (α - γ)) - μc :=
            sub_le_sub_right htle μc
          have hΦle : Φ (t - μc) ≤ Φ (Function.invFun Φ (1 - (α - γ)) - μc) :=
            hΦstrict.monotone hsub
          have hTrade_le :
              tradeOff P0 P1 α ≤
                Φ (Function.invFun Φ (1 - (α - γ)) - muParam f) + γ := by
            rw [hμc_eq] at hTrade_le_phi hΦle
            linarith
          have hExt_eq :
              gaussianTradeOffExt (muParam f) (α - γ) =
                gaussianTradeOff (muParam f) (α - γ) := by
            simp [gaussianTradeOffExt, not_lt_of_ge hβpos.le,
              not_lt_of_ge hβlt1.le]
          have hGauss_val :
              gaussianTradeOff (muParam f) (α - γ) =
                Φ (Function.invFun Φ (1 - (α - γ)) - muParam f) :=
            hgauss.1 (α - γ) hβpos hβlt1
          rw [hExt_eq, hGauss_val]
          exact hTrade_le
        · have hβle : α - γ ≤ 0 := le_of_not_gt hβpos
          have hExt1 : gaussianTradeOffExt (muParam f) (α - γ) = 1 := by
            by_cases hβlt : α - γ < 0
            · simp [gaussianTradeOffExt, hβlt]
            · have hβeq : α - γ = 0 := le_antisymm hβle (not_lt.mp hβlt)
              rw [hβeq]
              have h00 : ¬ (0 : ℝ) < 0 := by norm_num
              have h10 : ¬ (1 : ℝ) < 0 := by norm_num
              simp [gaussianTradeOffExt, h00, h10]
              exact hgauss.2.1
          rw [hExt1]
          linarith
  /- @proof-region region.root.86c8e29d087c end -/

end Statlib.Imported

