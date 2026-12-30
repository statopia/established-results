import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_58304858c9e74c54a473
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_fe2ce415812646b8b395
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

theorem Theorem_4_1
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ≥0∞)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 lam)) :
    let P0 : Measure X := (P theta0 : Measure X)
    let scale : ℕ → ℝ := sigma epsilon delta
    let q : Vec p → ℝ := qZero P0 score
    let C : ℝ≥0∞ := projectiveBenchmark P0 score J W kappa lam
    let window := fun (R : ℕ → ℝ) (n : ℕ) => neighborhood theta0 q (scale n) (R n)
    let normalize := fun (n : ℕ) (r : ℝ≥0∞) => ENNReal.ofReal ((scale n ^ 2)⁻¹) * r
    let normalizedMinimax := fun (R : ℕ → ℝ) (n : ℕ) =>
      normalize n (minimaxRisk P psi W n (epsilon n) (delta n) (window R n))
    C < ⊤ ∧
    (∃ R : ℕ → ℝ, AdmissibleWindow Theta theta0 q scale R ∧
      Tendsto (normalizedMinimax R) atTop (𝓝 C) ∧
      ∃ (part : ℕ → PositivePartition P0)
        (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
        (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts (part n) (M n)) ∧
        Tendsto (fun n : ℕ => normalize n
          (⨆ theta : {theta : Vec p // theta ∈ window R n}, risk P psi W (M n) theta.val))
          atTop (𝓝 C)) ∧
    (∀ R : ℕ → ℝ, AdmissibleWindow Theta theta0 q scale R →
      C ≤ Filter.liminf (normalizedMinimax R) atTop)
:= by
  /- @proof-region region.root.2470e2060ad4 begin -/
  intro P0 scale q C window normalize normalizedMinimax
  classical
  let traceRisk : ℝ := Matrix.trace (W * derivativeMatrix J * (fisher P0 score)⁻¹ * (derivativeMatrix J).transpose)
  have hCtop (hl : lam = ⊤) : C = ENNReal.ofReal traceRisk := by
    change projectiveBenchmark P0 score J W kappa lam = _
    simp only [projectiveBenchmark, if_pos hl, traceRisk]
  have hCfinite (hl : lam < ⊤) :
      C = ⨆ R : {r : ℝ // 0 < r}, ⨅ part : PositivePartition P0,
        partitionBenchmark part score J W kappa lam.toReal R.val := by
    change projectiveBenchmark P0 score J W kappa lam = _
    simp only [projectiveBenchmark, if_neg (ne_of_lt hl)]
  have hfixed (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a) :
      ∃ (part : PositivePartition P0) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
        (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts part (M n)) ∧
        Filter.limsup (fun n => normalize n (⨆ theta : {theta : Vec p // theta ∈ window (fun _ => R) n},
          risk P psi W (M n) theta.val)) atTop ≤ C + ENNReal.ofReal a := by
    by_cases htop : lam = ⊤
    · obtain ⟨part, M, hM, hlim⟩ := sampling_fixed_upper_66ab454b Theta hopen theta0 hzero P mu density
        hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa
        hgamma htau hkappaLimit (htop ▸ hlambdaLimit) R hR a ha
      refine ⟨part, M, hM, hlim.trans ?_⟩
      rw [hCtop htop]
      exact ENNReal.ofReal_add_le
    · by_cases hzeroLam : lam = 0
      · have h := privacy_histogram_upper_f743c9e3 Theta hopen theta0 hzero P mu density
          hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa
          hgamma htau hkappaLimit (hzeroLam ▸ hlambdaLimit) R a hR ha
        obtain ⟨part, M, hM, hlim⟩ := h
        refine ⟨part, M, hM, hlim.trans ?_⟩
        change projectiveBenchmark P0 score J W kappa 0 + ENNReal.ofReal a ≤
          projectiveBenchmark P0 score J W kappa lam + ENNReal.ofReal a
        rw [hzeroLam]
      · have hfin : lam < ⊤ := lt_of_le_of_ne le_top htop
        obtain ⟨part, M, hM, hlim⟩ := transition_fixed_upper_df22dd05 Theta hopen theta0 hzero P mu density
          hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa
          lam (bot_lt_iff_ne_bot.mpr hzeroLam) hfin hgamma htau hkappaLimit hlambdaLimit R hR a ha
        refine ⟨part, M, hM, hlim.trans (add_le_add_left ?_ _)⟩
        rw [hCfinite hfin]
        exact le_iSup (fun r : {r : ℝ // 0 < r} => ⨅ part : PositivePartition P0,
          partitionBenchmark part score J W kappa lam.toReal r.val) ⟨R, hR⟩
  have hminmono (R S : ℕ → ℝ) (n : ℕ) (hRS : R n ≤ S n) :
      normalizedMinimax R n ≤ normalizedMinimax S n := by
    apply mul_le_mul_left'
    unfold Efficiency41.minimaxRisk
    apply iInf_mono
    intro M
    apply iSup_le
    intro theta
    have ht : theta.val ∈ window S n := by
      rcases theta.property with ⟨h, hh, he⟩
      exact ⟨h, le_trans hh hRS, he⟩
    exact le_iSup (fun a : {a : Vec p // a ∈ window S n} => risk P psi W M.val a.val) ⟨theta.val, ht⟩
  have hlowerTransition (hl0 : 0 < lam) (hlfin : lam < ⊤) (R : ℕ → ℝ)
      (hR : AdmissibleWindow Theta theta0 q scale R) : C ≤ liminf (normalizedMinimax R) atTop := by
    rw [hCfinite hlfin]
    apply iSup_le
    intro r
    have h := transition_fixed_lower_57996f26 Theta hopen theta0 hzero P mu density
      hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa
      lam hl0 hlfin hgamma htau hkappaLimit hlambdaLimit r.val r.property
    refine h.trans (Filter.liminf_le_liminf ?_)
    filter_upwards [hR.1.eventually_ge_atTop r.val] with n hn
    exact hminmono (fun _ => r.val) R n hn
  obtain ⟨hcenter, hL1, hident, c, hc, hqc⟩ := first_order_dqm_749ae9aa
    Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  have hlowerPrivacy (hl : lam = 0) (R : ℕ → ℝ)
      (hR : AdmissibleWindow Theta theta0 q scale R) : C ≤ liminf (normalizedMinimax R) atTop := by
    let t := tau epsilon delta
    let L : ℕ → ℝ := fun n => (n : ℝ) * gamma (epsilon n) (delta n) ^ 2
    have hLnonneg (n : ℕ) : 0 ≤ L n := by dsimp [L]; positivity
    have hL0 : Tendsto L atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hl ▸ hlambdaLimit)
      have hEq (n : ℕ) : (lambdaSeq epsilon delta n).toReal = L n :=
        ENNReal.toReal_ofReal (hLnonneg n)
      simpa only [Function.comp_def, hEq, ENNReal.toReal_zero] using h
    have htPos : ∀ᶠ n in atTop, 0 < t n :=
      (htau.eventually_ge_atTop (1 : ℝ)).mono (fun _ hn => zero_lt_one.trans_le hn)
    have htSq (n : ℕ) (hn : 0 < n) (ht : 0 < t n) : (t n * scale n)^2 = 1 + L n := by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have htne : t n ≠ 0 := ht.ne'
      have ht2 : t n ^ 2 ≠ 0 := pow_ne_zero 2 htne
      have htsq : t n ^ 2 = (n : ℝ) * L n := by dsimp [t, L, tau]; ring
      have hs : scale n ^ 2 = (n : ℝ)⁻¹ + (t n ^ 2)⁻¹ := by
        change Real.sqrt _ ^ 2 = _
        exact Real.sq_sqrt (by positivity)
      rw [mul_pow, hs, mul_add, mul_inv_cancel₀ ht2, htsq]
      field_simp [hn'.ne']
      <;> ring
    have htScale : Tendsto (fun n => t n * scale n) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hL0).sqrt
      have he : (fun n => Real.sqrt (1 + L n)) =ᶠ[atTop] fun n => t n * scale n := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), htPos] with n hn ht
        rw [← htSq n hn ht, Real.sqrt_sq_eq_abs, abs_of_nonneg]
        exact mul_nonneg ht.le (Real.sqrt_nonneg _)
      exact (by simpa using h.congr' he)
    let S : ℕ → ℝ := fun n => if 0 < t n then (t n * scale n) * R n else 0
    have hSdiv : (fun n => S n / t n) =ᶠ[atTop] fun n => scale n * R n := by
      filter_upwards [htPos] with n hn
      simp only [S, if_pos hn]
      field_simp [hn.ne']
    have hSTop : Tendsto S atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      have hhalf := (tendsto_order.mp htScale).1 (1/2 : ℝ) (by norm_num)
      filter_upwards [htPos, hhalf, hR.1.eventually_ge_atTop (2 * max a 0)] with n ht hh hr
      simp only [S, if_pos ht]
      have hr0 : 0 ≤ R n := (by positivity : 0 ≤ 2 * max a 0).trans hr
      have hh' := mul_le_mul_of_nonneg_right hh.le hr0
      have ha : a ≤ max a 0 := le_max_left _ _
      linarith
    have hEnd := (_root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.paper_fd15edea3fe345489d38a70cd2606bb2
      Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW kappa hkappa).1
    have hsmul (a : ℝ) (ha : 0 ≤ a) (h : Vec p) : q (a • h) = a * q h := by
      change qZero P0 score (a • h) = a * qZero P0 score h
      unfold qZero
      have he (x : X) : scoreEval score (a • h) x = a * scoreEval score h x := by
        unfold scoreEval
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (a * h j) * score x j = a * (h j * score x j)
        ring
      simp only [he, abs_mul, abs_of_nonneg ha, integral_const_mul]
      ring
    have hwEq (n : ℕ) (hn : 0 < n) (ht : 0 < t n) :
        neighborhood theta0 q (t n)⁻¹ (S n) = window R n := by
      have hscale : 0 < scale n := by
        change 0 < Real.sqrt ((n : ℝ)⁻¹ + (t n ^ 2)⁻¹)
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        positivity
      have ha := mul_pos ht hscale
      have he : (t n)⁻¹ * (t n * scale n) = scale n := by
        rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      ext θ
      change θ ∈ neighborhood theta0 q (t n)⁻¹ (S n) ↔ θ ∈ neighborhood theta0 q (scale n) (R n)
      constructor
      · rintro ⟨h, hh, rfl⟩
        change q h ≤ S n at hh
        simp only [S, if_pos ht] at hh
        refine ⟨(t n * scale n)⁻¹ • h, ?_, ?_⟩
        · change q ((t n * scale n)⁻¹ • h) ≤ R n
          rw [hsmul _ (inv_nonneg.mpr ha.le)]
          calc
            _ ≤ (t n * scale n)⁻¹ * ((t n * scale n) * R n) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ha.le)
            _ = R n := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
        · dsimp only
          rw [smul_smul]
          have hcoef : scale n * (t n * scale n)⁻¹ = (t n)⁻¹ := by field_simp [ht.ne', hscale.ne']
          rw [hcoef]
      · rintro ⟨h, hh, rfl⟩
        refine ⟨(t n * scale n) • h, ?_, ?_⟩
        · change q ((t n * scale n) • h) ≤ S n
          simp only [S, if_pos ht, hsmul _ ha.le]
          exact mul_le_mul_of_nonneg_left hh ha.le
        · dsimp only
          rw [smul_smul, he]
    have hSsub (n : ℕ) (hn : 0 < n) : neighborhood theta0 q (t n)⁻¹ (S n) ⊆ Theta := by
      by_cases ht : 0 < t n
      · rw [hwEq n hn ht]
        exact (hR.2.2 n hn).2
      · have ht0 : t n = 0 := by
          have hp := hprivacy n hn
          have hexp : 1 ≤ Real.exp (epsilon n) := by simpa using Real.exp_le_exp.mpr hp.1
          have hgn : 0 ≤ gamma (epsilon n) (delta n) := by unfold gamma; linarith [hp.2.1]
          exact le_antisymm (le_of_not_gt ht) (mul_nonneg (by positivity : 0 ≤ (n : ℝ)) hgn)
        rintro θ ⟨h, hh, rfl⟩
        simpa [ht0] using hzero
    have hLow := _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.paper_811002266c1544618e543d58bfb35d57
      Theta hopen theta0 hzero P mu density hdensity score hscore hL1 hident psi J hJ W hW epsilon delta
      hprivacy kappa hkappa hgamma htau hkappaLimit (hl ▸ hlambdaLimit) S hSTop (hR.2.1.congr' hSdiv.symm) (by
        intro n hn
        change (fun h : Vec p => theta0 + (t n)⁻¹ • S n • h) '' {h | q h ≤ 1} ⊆ Theta
        rintro θ ⟨h, hh, rfl⟩
        have hSn : 0 ≤ S n := by
          by_cases ht : 0 < t n
          · simp only [S, if_pos ht]
            exact mul_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _)) (hR.2.2 n hn).1.le
          · simp [S, ht]
        apply hSsub n hn
        refine ⟨S n • h, ?_, rfl⟩
        change q (S n • h) ≤ S n
        rw [hsmul _ hSn]
        simpa using mul_le_mul_of_nonneg_left hh hSn)
    have hBench : C = _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.ambientBenchmark P0 score J W kappa := by
      change projectiveBenchmark P0 score J W kappa lam = _
      rw [hl]
      have hp : projectiveBenchmark P0 score J W kappa 0 =
          _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.projectiveBenchmark P0 score J W kappa 0 := by
        unfold projectiveBenchmark _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.projectiveBenchmark
        have hz : (0 : ℝ≥0∞) ≠ ⊤ := by simp
        simp only [if_neg hz, ENNReal.toReal_zero]
        apply iSup_congr
        intro r
        apply le_antisymm
        · apply le_iInf
          intro part
          let Q : PositivePartition P0 := ⟨part.size, part.label, part.measurable_label, part.positive⟩
          refine (iInf_le _ Q).trans ?_
          rfl
        · apply le_iInf
          intro part
          let Q : _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.PositivePartition P0 :=
            ⟨part.size, part.label, part.measurable_label, part.positive⟩
          refine (iInf_le _ Q).trans ?_
          rfl
      rw [hp, hEnd]
      unfold _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.ambientBenchmark
      unfold _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientBenchmark
      unfold _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.ambientRisk
      have hpv (K : Kernel (_root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.TangentSpace P0) (Vec m)) :
          _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.profilePrivateOn
            _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientDist kappa K ↔
          _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.profilePrivate kappa K := by
        unfold _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.profilePrivateOn
          _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.profilePrivate
          _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.profileDelta
          _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.tangentDist
          _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientDist
        have hphi (d : ℝ) :
            _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.phi kappa d =
              ∫ s in (0 : ℝ)..d, Real.exp (kappa * s) := by
          unfold _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.phi
          by_cases hk : kappa = 0
          · simp [hk, intervalIntegral.integral_const]
          · rw [if_neg hk]
            have hh : (∫ s in (0 : ℝ)..d, Real.exp (kappa * s)) =
                Real.exp (kappa * d) / kappa - Real.exp (kappa * 0) / kappa := by
              apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (kappa * x) / kappa)
              · intro x _
                have hd := (((hasDerivAt_id x).const_mul kappa).exp).div_const kappa
                simpa [mul_div_cancel_right₀ _ hk] using hd
              · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
            rw [hh, mul_zero, Real.exp_zero, sub_div]
        simp only [hphi]
      have hsCenter (h : Vec p) : (∫ x, scoreEval score h x ∂P0) = 0 := by
        have hi : Integrable score P0 := hscoreL2.integrable (by norm_num)
        have hcoord (i : Fin p) : (∫ x, score x i ∂P0) = 0 := by
          have he := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
          rw [hcenter, map_zero] at he
          exact he
        unfold scoreEval
        rw [integral_finset_sum]
        · simp only [integral_const_mul, hcoord, mul_zero, Finset.sum_const_zero]
        · intro i _
          exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi).const_mul (h i)
      have hScoreAE (h : Vec p) :
          (↑↑↑(_root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientScore score hscoreL2 h) : X → ℝ) =ᶠ[ae P0]
            scoreEval score h := by
        dsimp only [_root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientScore]
        refine (MemLp.coeFn_toLp (E := ℝ) _).trans ?_
        change (fun x => scoreEval score h x - (∫ y, scoreEval score h y ∂P0)) =ᶠ[ae P0] scoreEval score h
        simp only [hsCenter h, sub_zero]
        rfl
      apply le_antisymm
      · apply le_iInf
        intro K
        refine (iInf_le _ ⟨K.val, (hpv _).2 K.property⟩).trans ?_
        apply iSup_le
        intro h
        refine le_trans ?_ (le_iSup (fun h' : Vec p => _) h)
        let f := _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientScore score hscoreL2 h
        have hf : (↑↑↑f : X → ℝ) =ᶠ[ae P0] scoreEval score h := hScoreAE h
        exact le_iSup (fun v => ∫⁻ z, _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.loss W z (J h) ∂(K.val v.val))
          (⟨f, hf⟩ : {v : _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.TangentSpace P0 //
            (↑↑↑v : X → ℝ) =ᶠ[ae P0] scoreEval score h})
      · apply le_iInf
        intro K
        refine (iInf_le _ ⟨K.val, (hpv _).1 K.property⟩).trans ?_
        apply iSup_le
        intro h
        apply iSup_le
        rintro ⟨f, hf⟩
        let g := _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientScore score hscoreL2 h
        have he : f = g := Subtype.ext (Lp.ext (hf.trans (hScoreAE h).symm))
        change (∫⁻ z, Efficiency41.loss W z (J h) ∂(K.val f)) ≤ _
        rw [he]
        exact le_iSup (fun h' : Vec p => ∫⁻ z, Efficiency41.loss W z (J h') ∂(K.val
          (_root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants.ambientScore score hscoreL2 h'))) h
    let D : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (t n ^ 2) *
      Efficiency41.minimaxRisk P psi W n (epsilon n) (delta n) (window R n)
    have hD : C ≤ liminf D atTop := by
      rw [hBench]
      refine hLow.trans (liminf_le_liminf ?_)
      filter_upwards [eventually_ge_atTop (1 : ℕ), htPos] with n hn ht
      change ENNReal.ofReal (t n ^ 2) * _ ≤ D n
      dsimp only [D]
      apply mul_le_mul_left'
      unfold _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.minimaxRisk
        Efficiency41.minimaxRisk
      apply le_iInf
      intro M
      refine (iInf_le _ ⟨M.val, ?priv⟩).trans ?risk
      case priv => exact M.property
      case risk =>
        apply iSup_le
        intro θ
        have hθ : θ.val ∈ window R n := by
          rw [← hwEq n hn ht]
          obtain ⟨h, hh, he⟩ := θ.property
          refine ⟨S n • h, ?_, he⟩
          change q (S n • h) ≤ S n
          have hSn : 0 ≤ S n := by
            simp only [S, if_pos ht]
            exact mul_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _)) (hR.2.2 n hn).1.le
          rw [hsmul _ hSn]
          exact (mul_le_mul_of_nonneg_left hh hSn).trans_eq (mul_one _)
        exact le_iSup (fun v : {θ : Vec p // θ ∈ window R n} => risk P psi W M.val v.val) ⟨θ.val, hθ⟩
    let a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((t n * scale n) ^ 2)⁻¹
    have ha : Tendsto a atTop (𝓝 1) := by
      have h := (htScale.pow 2).inv₀ (by norm_num)
      simpa [a, Function.comp_def] using
        (ENNReal.continuous_ofReal.continuousAt (x := ((1 : ℝ) ^ 2)⁻¹)).tendsto.comp h
    have he : (a * D) =ᶠ[atTop] normalizedMinimax R := by
      filter_upwards [htPos] with n ht
      change ENNReal.ofReal ((t n * scale n) ^ 2)⁻¹ *
        (ENNReal.ofReal (t n ^ 2) * _) = ENNReal.ofReal (scale n ^ 2)⁻¹ * _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((t n * scale n) ^ 2)⁻¹)]
      congr 2
      rw [mul_pow, mul_inv, mul_comm ((t n ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), mul_one]
    have hmul := ENNReal.le_liminf_mul (f := atTop) (u := a) (v := D)
    rw [ha.liminf_eq, one_mul, liminf_congr he] at hmul
    exact hD.trans hmul
  have hlower (R : ℕ → ℝ) (hR : AdmissibleWindow Theta theta0 q scale R) :
      C ≤ liminf (normalizedMinimax R) atTop := by
    by_cases htop : lam = ⊤
    · rw [hCtop htop]
      exact sampling_window_lower_9a4cb239 Theta hopen theta0 hzero P mu density hdensity score hscore
        hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy (htop ▸ hlambdaLimit) R hR
    · by_cases hl : lam = 0
      · exact hlowerPrivacy hl R hR
      · exact hlowerTransition (bot_lt_iff_ne_bot.mpr hl) (lt_of_le_of_ne le_top htop) R hR
  have hscaleNonneg (n : ℕ) : 0 ≤ scale n := by
    change 0 ≤ Real.sqrt _
    positivity
  have hscalePos (n : ℕ) (hn : 0 < n) : 0 < scale n := by
    change 0 < Real.sqrt ((n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hscale0 : Tendsto scale atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n => (tau epsilon delta n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp htau
    have h := (hnat.add (ht.pow 2)).sqrt
    simpa [scale, sigma, inv_pow] using h
  have hminle (R : ℕ → ℝ) (n : ℕ) (K : Kernel (Fin n → X) (Vec m))
      (hK : Private (epsilon n) (delta n) K) :
      normalizedMinimax R n ≤ normalize n (⨆ theta : {theta : Vec p // theta ∈ window R n},
        risk P psi W K theta.val) := by
    apply mul_le_mul_left'
    exact iInf_le (fun L : {L : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) L} =>
      ⨆ theta : {theta : Vec p // theta ∈ window R n}, risk P psi W L.val theta.val) ⟨K, hK⟩
  have hCfin : C < ⊤ := by
    by_cases hl : lam = ⊤
    · rw [hCtop hl]
      exact ENNReal.ofReal_lt_top
    · obtain ⟨part, K, B, hK, hB, hbound, hC⟩ := finite_benchmark_bound_99a4f79d
        Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hcenter hFisher
        J W hW kappa hkappa lam (lt_of_le_of_ne le_top hl)
      exact hC.trans_lt hB
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen theta0 hzero
  have hcontain (n : ℕ) (r : ℝ) (hr : scale n * r < c * ρ) :
      neighborhood theta0 q (scale n) r ⊆ Theta := by
    rintro θ ⟨h, hh, rfl⟩
    apply hball
    have hh' : c * ‖h‖ ≤ r := (hqc h).trans hh
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hscaleNonneg n)]
    by_contra! hbad
    have h1 := mul_le_mul_of_nonneg_left hbad hc.le
    have h2 := mul_le_mul_of_nonneg_left hh' (hscaleNonneg n)
    nlinarith only [h1, h2, hr]
  let r : ℕ → ℝ := fun j => (j : ℝ) + 1
  let b : ℕ → ℝ := fun j => (r j)⁻¹
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hb (j : ℕ) : 0 < b j := inv_pos.mpr (hr j)
  have hrTop : Tendsto r atTop atTop := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [r, add_comm] using h
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hrTop
  have stages (j : ℕ) := hfixed (r j) (hr j) (b j / 2) (by positivity)
  choose parts rules hRules hStages using stages
  let U (R : ℕ → ℝ) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)) (n : ℕ) : ℝ≥0∞ :=
    normalize n (⨆ theta : {theta : Vec p // theta ∈ window R n}, risk P psi W (M n) theta.val)
  have threshold (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
      U (fun _ => r j) (rules j) n ≤ C + ENNReal.ofReal (b j) ∧
        scale n * r j ≤ b j ∧ scale n * r j < c * ρ := by
    have hsmall : ENNReal.ofReal (b j / 2) < ENNReal.ofReal (b j) :=
      (ENNReal.ofReal_lt_ofReal_iff (hb j)).2 (by linarith [hb j])
    have hlim : limsup (U (fun _ => r j) (rules j)) atTop < C + ENNReal.ofReal (b j) :=
      (hStages j).trans_lt (ENNReal.add_lt_add_left (ne_of_lt hCfin) hsmall)
    have hs : Tendsto (fun n => scale n * r j) atTop (𝓝 (0 : ℝ)) := by
      simpa using hscale0.mul (tendsto_const_nhds (x := r j))
    apply eventually_atTop.mp
    filter_upwards [eventually_lt_of_limsup_lt hlim,
      (tendsto_order.mp hs).2 _ (hb j), (tendsto_order.mp hs).2 _ (mul_pos hc hρ)] with n hn h1 h2
    exact ⟨hn.le, h1.le, h2⟩
  choose N hN using threshold
  let stage (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have hstageSpec : ∀ n ≥ N 0, N (stage n) ≤ n := by
    intro n hn
    exact Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have hstageTop : Tendsto stage atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max (N j) j)] with n hn
    exact Nat.le_findGreatest ((le_max_right _ _).trans hn) ((le_max_left _ _).trans hn)
  let R : ℕ → ℝ := fun n => if N 0 ≤ n then r (stage n) else (c * ρ) / (2 * scale n)
  let M : (n : ℕ) → Kernel (Fin n → X) (Vec m) := fun n => rules (stage n) n
  have hRtail : R =ᶠ[atTop] fun n => r (stage n) := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    simp [R, hn]
  have hprod : Tendsto (fun n => scale n * R n) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop (N 0)] with n hn
      have : 0 ≤ scale n * R n := by
        rw [show R n = r (stage n) by simp [R, hn]]
        exact mul_nonneg (hscaleNonneg n) (hr _).le
      exact ha.trans_le this
    · intro a ha
      filter_upwards [eventually_ge_atTop (N 0), (tendsto_order.mp (hb0.comp hstageTop)).2 a ha] with n hn hb'
      rw [show R n = r (stage n) by simp [R, hn]]
      exact (hN (stage n) n (hstageSpec n hn)).2.1.trans_lt hb'
  have hRadm : AdmissibleWindow Theta theta0 q scale R := by
    refine ⟨(hrTop.comp hstageTop).congr' hRtail.symm, hprod, ?_⟩
    intro n hn
    by_cases ht : N 0 ≤ n
    · rw [show R n = r (stage n) by simp [R, ht]]
      exact ⟨hr _, hcontain n _ (hN (stage n) n (hstageSpec n ht)).2.2⟩
    · have hs := hscalePos n hn
      rw [show R n = (c * ρ) / (2 * scale n) by simp [R, ht]]
      refine ⟨div_pos (mul_pos hc hρ) (by positivity), hcontain n _ ?_⟩
      have he : scale n * (c * ρ / (2 * scale n)) = c * ρ / 2 := by
        field_simp [hs.ne']
      rw [he]
      linarith [mul_pos hc hρ]
  have hMev : ∀ᶠ n in atTop, normalizedMinimax R n ≤ U R M n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact hminle R n (M n) (hRules (stage n) n hn).1
  have hUB : limsup (U R M) atTop ≤ C := by
    have htail : U R M ≤ᶠ[atTop] fun n => C + ENNReal.ofReal (b (stage n)) := by
      filter_upwards [eventually_ge_atTop (N 0)] with n hn
      have he : R n = r (stage n) := by simp [R, hn]
      change normalize n (⨆ θ : {θ : Vec p // θ ∈ neighborhood theta0 q (scale n) (R n)},
        risk P psi W (rules (stage n) n) θ.val) ≤ _
      rw [he]
      exact (hN (stage n) n (hstageSpec n hn)).1
    have hlim : Tendsto (fun n => C + ENNReal.ofReal (b (stage n))) atTop (𝓝 C) := by
      have hz : Tendsto (fun n => ENNReal.ofReal (b (stage n))) atTop (𝓝 (0 : ℝ≥0∞)) := by
        simpa using (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
          (hb0.comp hstageTop)
      simpa using (tendsto_const_nhds (x := C)).add hz
    exact (limsup_le_limsup htail).trans_eq hlim.limsup_eq
  have hLB := hlower R hRadm
  refine ⟨hCfin, ⟨R, hRadm, ?_, parts ∘ stage, M, ?_, ?_⟩, hlower⟩
  · exact tendsto_of_le_liminf_of_limsup_le hLB ((limsup_le_limsup hMev).trans hUB)
  · intro n hn
    exact hRules (stage n) n hn
  · exact tendsto_of_le_liminf_of_limsup_le (hLB.trans (liminf_le_liminf hMev)) hUB
  /- @proof-region region.root.2470e2060ad4 end -/

end Statlib.Imported

