import Lean
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Vocabulary
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.ProvedNodes
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Base

namespace PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Statlib

theorem paper_7bcf31a902b74a24a90ce3ff5051125f
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (h_n_pos : ∀ k, 0 < n k)
    (h_n_even : ∀ k, Even (n k))
    (h_p_pos : ∀ k, 0 < p k)
    (h_n_top : Tendsto n atTop atTop)
    (h_p_top : Tendsto p atTop atTop)
    (gamma : ℝ)
    (h_aspect : Tendsto (fun k => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (h_gamma : 0 < gamma)
    (C : ℝ) (h_C : 0 < C)
    (Sigma : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma_psd : ∀ k, (Sigma k).PosSemidef)
    (hSigma_bound : ∀ k i, (hSigma_psd k).isHermitian.eigenvalues i ≤ C)
    (H : ProbabilityMeasure ℝ)
    (hH_support : ∀ᵐ x ∂(H : Measure ℝ), 0 ≤ x)
    (hH_weak : Tendsto
      (fun k => Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure
        (Sigma k) (hSigma_psd k).isHermitian)
      atTop (𝓝 H))
    (Z : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hZ_meas : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      Measurable (fun ω => Z k ω (g, i) j))
    (hZ_indep : ∀ k,
      iIndepFun (fun (ij : (Fin 2 × Fin (n k / 2)) × Fin (p k)) ω =>
        Z k ω ij.1 ij.2) μ)
    (hZ_normal : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      Measure.map (fun ω => Z k ω (g, i) j) μ = gaussianReal 0 1)
    (X : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hX_eq : ∀ k ω, X k ω = Z k ω * Matrix.PosSemidef.sqrt (hSigma_psd k))
    (F Fcomp : ProbabilityMeasure ℝ)
    (hF_support : ∀ᵐ x ∂(F : Measure ℝ), 0 ≤ x)
    (hFcomp_support : ∀ᵐ x ∂(Fcomp : Measure ℝ), 0 ≤ x)
    (m v : ℂ → ℂ)
    (hm_measure : ∀ z, stieltjesDomain z →
      m z = stieltjesTransformComplex F z)
    (hv_measure : ∀ z, stieltjesDomain z →
      v z = stieltjesTransformComplex Fcomp z)
    (hm_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ m z ∧ deriv m z = stieltjesDerivativeComplex F z)
    (hv_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ v z ∧
        deriv v z = (gamma : ℂ) * (deriv m z - (z ^ (2 : ℕ))⁻¹) +
          (z ^ (2 : ℕ))⁻¹)
    (hdual : ∀ z, stieltjesDomain z →
      (gamma : ℂ) * (m z + z⁻¹) = v z + z⁻¹)
    (hm_trace_ae : ∀ z, stieltjesDomain z → ∀ᵐ ω ∂μ,
      Tendsto (fun k => matrixStieltjesTrace
        (centeredSampleCovarianceMatrix (n k) (X k ω)) z) atTop (𝓝 (m z)))
    (hm_trace_integrable : ∀ z, stieltjesDomain z → ∀ k,
      Integrable (fun ω => matrixStieltjesTrace
        (centeredSampleCovarianceMatrix (n k) (X k ω)) z) μ)
    (hm_trace_expect : ∀ z, stieltjesDomain z →
      Tendsto (fun k => ∫ ω, matrixStieltjesTrace
        (centeredSampleCovarianceMatrix (n k) (X k ω)) z ∂μ) atTop (𝓝 (m z)))
    (lam : ℝ) (hlam : 0 < lam) (hv_ne_zero : v (-(lam : ℂ)) ≠ 0) :
    (∀ᵐ ω ∂μ, Tendsto
      (fun k => ridgeSigmaTrace (Sigma k)
        (centeredSampleCovarianceMatrix (n k) (X k ω)) lam)
      atTop (𝓝 (-(deriv (kappaFromV gamma v) lam)))) ∧
    (-(deriv (kappaFromV gamma v) lam) =
      ((v (-(lam : ℂ)) - (lam : ℂ) * deriv v (-(lam : ℂ))) /
        ((gamma : ℂ) * ((lam : ℂ) * v (-(lam : ℂ))) ^ (2 : ℕ))).re)
:= by
  /- @proof-region region.root.11169ee47fc2 begin -/
  constructor
  · let M : ℝ := (∫ x : ℝ, |x| ^ (12 : ℕ) ∂gaussianReal 0 1) + 1
    have hint_nonneg : 0 ≤ ∫ x : ℝ, |x| ^ (12 : ℕ) ∂gaussianReal 0 1 :=
      MeasureTheory.integral_nonneg (fun x => pow_nonneg (abs_nonneg x) (12 : ℕ))
    have hM : 0 < M := by
      dsimp [M]
      linarith
    have hmean_gauss : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by
      simpa using (ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1))
    have hsq_gauss : ∫ x : ℝ, x ^ (2 : ℕ) ∂gaussianReal 0 1 = 1 := by
      have h := ProbabilityTheory.variance_of_integral_eq_zero
        (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
        measurable_id.aemeasurable hmean_gauss
      rw [ProbabilityTheory.variance_fun_id_gaussianReal] at h
      simpa using h.symm
    have hZ_mean : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
        ∫ ω, Z k ω (g, i) j ∂μ = 0 := by
      intro k g i j
      have hmap := hZ_normal k g i j
      have h := MeasureTheory.integral_map (μ := μ)
        (φ := fun ω : Ω => Z k ω (g, i) j) (f := fun x : ℝ => x)
        (hZ_meas k g i j).aemeasurable continuous_id.aestronglyMeasurable
      rw [hmap] at h
      rw [← h]
      exact hmean_gauss
    have hZ_var : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
        ∫ ω, (Z k ω (g, i) j) ^ (2 : ℕ) ∂μ = 1 := by
      intro k g i j
      have hmap := hZ_normal k g i j
      have h := MeasureTheory.integral_map (μ := μ)
        (φ := fun ω : Ω => Z k ω (g, i) j) (f := fun x : ℝ => x ^ (2 : ℕ))
        (hZ_meas k g i j).aemeasurable
        (continuous_id.pow (2 : ℕ)).aestronglyMeasurable
      rw [hmap] at h
      rw [← h]
      exact hsq_gauss
    have hZ_moment : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
        ∫ ω, |Z k ω (g, i) j| ^ (12 : ℕ) ∂μ ≤ M := by
      intro k g i j
      have hmap := hZ_normal k g i j
      have h := MeasureTheory.integral_map (μ := μ)
        (φ := fun ω : Ω => Z k ω (g, i) j) (f := fun x : ℝ => |x| ^ (12 : ℕ))
        (hZ_meas k g i j).aemeasurable
        (continuous_abs.pow (12 : ℕ)).aestronglyMeasurable
      rw [hmap] at h
      rw [← h]
      dsimp [M]
      linarith
    obtain ⟨Ω0, hΩ0, hprops⟩ :=
      ext_ledoit_peche_trace_functional_limit_for_sigma_db4d645b
        (μ := μ) (n := n) (p := p)
        (h_n_pos := h_n_pos) (h_n_even := h_n_even) (h_p_pos := h_p_pos)
        (h_n_top := h_n_top) (h_p_top := h_p_top)
        (gamma := gamma) (h_aspect := h_aspect) (h_gamma := h_gamma)
        (B := C) (h_B := h_C) (Sigma := Sigma)
        (hSigma_psd := hSigma_psd) (hSigma_bound := hSigma_bound)
        (H := H) (hH_support := hH_support) (hH_weak := hH_weak)
        (M := M) (h_M := hM)
        (Z := Z) (hZ_meas := hZ_meas) (hZ_indep := hZ_indep)
        (hZ_mean := hZ_mean) (hZ_var := hZ_var) (hZ_moment := hZ_moment)
        (X := X) (hX_eq := hX_eq)
        (F := F) (Fcomp := Fcomp)
        (hF_support := hF_support) (hFcomp_support := hFcomp_support)
        (m := m) (v := v)
        (hm_measure := hm_measure) (hv_measure := hv_measure)
        (hm_deriv_formula := hm_deriv_formula)
        (hv_deriv_formula := hv_deriv_formula) (hdual := hdual)
    have hdom0 : stieltjesDomain (-(lam : ℂ)) := by
      apply Or.inr
      simpa using neg_lt_zero.mpr hlam
    have hv_cont : ContinuousAt (fun z : ℂ => v (-z)) (lam : ℂ) := by
      have h1 : ContinuousAt v (-(lam : ℂ)) :=
        (hv_deriv_formula _ hdom0).1.continuousAt
      have h2 : ContinuousAt (fun z : ℂ => -z) (lam : ℂ) :=
        continuous_neg.continuousAt
      simpa [Function.comp_def] using h1.comp h2
    have h_ball_eventually : ∀ᶠ z in 𝓝 (lam : ℂ), v (-z) ≠ 0 := by
      have hnorm_pos : 0 < ‖v (-(lam : ℂ))‖ := norm_pos_iff.mpr hv_ne_zero
      have hev := hv_cont.tendsto.eventually
        (Metric.ball_mem_nhds (v (-(lam : ℂ))) hnorm_pos)
      filter_upwards [hev] with z hz hzero
      have : ‖v (-(lam : ℂ))‖ < ‖v (-(lam : ℂ))‖ := by
        simpa [Metric.mem_ball, hzero] using hz
      exact lt_irrefl _ this
    rcases Metric.mem_nhds_iff.mp h_ball_eventually with ⟨ε0, hε0, hballsub⟩
    let r : ℝ := min (ε0 / 2) (lam / 4)
    have hr_pos : 0 < r := lt_min (half_pos hε0) (by linarith)
    have hr_lt : r < lam / 2 :=
      lt_of_le_of_lt (min_le_right (ε0 / 2) (lam / 4)) (by linarith)
    let U : Set ℂ := {z : ℂ | ‖z - (lam : ℂ)‖ < r}
    have hU_isopen : IsOpen U := by
      have hU_eq : U = Metric.ball (lam : ℂ) r := by
        ext z
        simp [U, Metric.mem_ball, dist_eq_norm]
      rw [hU_eq]
      exact Metric.isOpen_ball
    have hU_ne : ∀ z ∈ U, v (-z) ≠ 0 := by
      intro z hz
      apply hballsub
      rw [Metric.mem_ball]
      have hz' : ‖z - (lam : ℂ)‖ < r := hz
      have hr_le : r ≤ ε0 / 2 := min_le_left (ε0 / 2) (lam / 4)
      have hdist : dist z (lam : ℂ) = ‖z - (lam : ℂ)‖ := dist_eq_norm _ _
      rw [hdist]
      linarith
    have hU_re_pos : ∀ z ∈ U, 0 < z.re := by
      intro z hz
      have hzlt : ‖z - (lam : ℂ)‖ < lam / 2 := lt_trans hz hr_lt
      have hre : |z.re - lam| ≤ ‖z - (lam : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (z - (lam : ℂ))
      have habs : |z.re - lam| < lam / 2 := lt_of_le_of_lt hre hzlt
      have hlow := (abs_lt.mp habs).1
      linarith
    have hU_ne_zero : ∀ z ∈ U, z ≠ 0 := by
      intro z hz hz0
      have hpos := hU_re_pos z hz
      rw [hz0] at hpos
      simp at hpos
    have hU_neg_domain : ∀ z ∈ U, stieltjesDomain (-z) := by
      intro z hz
      apply Or.inr
      have hpos := hU_re_pos z hz
      simpa using neg_lt_zero.mpr hpos
    have hcentered_psd : ∀ k (ω : Ω),
        (centeredSampleCovarianceMatrix (n k) (X k ω)).PosSemidef := by
      intro k ω
      let R : Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ :=
        Matrix.of (fun gi j =>
          X k ω gi j - twoClassSampleMean (X k ω) gi.1 j)
      have hRpsd : (R.transpose * R).PosSemidef := by
        have h := Matrix.posSemidef_self_mul_conjTranspose R.transpose
        simpa [Matrix.conjTranspose, Matrix.transpose_transpose] using h
      have hS_eq : centeredSampleCovarianceMatrix (n k) (X k ω) =
          ((n k : ℝ)⁻¹) • (R.transpose * R) := by
        ext j l
        simp [centeredSampleCovarianceMatrix, R, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply,
          Fintype.sum_prod_type]
      rw [hS_eq]
      apply Matrix.PosSemidef.smul hRpsd
      exact inv_nonneg.mpr (Nat.cast_nonneg (n k))
    let Fk : ℕ → Ω → ℂ → ℂ := fun k ω z =>
      (p k : ℂ)⁻¹ * Matrix.trace
        ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
          ((centeredSampleCovarianceMatrix (n k) (X k ω)).map
              (fun x : ℝ => (x : ℂ)) +
            z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ))⁻¹)
    have hfinite : ∀ k (ω : Ω),
        (∀ z ∈ U,
          IsUnit ((centeredSampleCovarianceMatrix (n k) (X k ω)).map
              (fun x : ℝ => (x : ℂ)) +
            z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ))) ∧
        (∀ z ∈ U, DifferentiableAt ℂ (Fk k ω) z) ∧
        (∀ z ∈ U, ‖Fk k ω z‖ ≤ 2 * C / lam) ∧
        deriv (Fk k ω) (lam : ℂ) =
          -((ridgeSigmaTrace (Sigma k)
            (centeredSampleCovarianceMatrix (n k) (X k ω)) lam : ℝ) : ℂ) := by
      intro k ω
      have h := finite_resolvent_trace_analytic_bound_c46da00d
        (p := p k) (hp := h_p_pos k)
        (C := C) (hC := h_C) (lam := lam) (hlam := hlam)
        (r := r) (hr_pos := hr_pos) (hr_lt := hr_lt)
        (Sigma := Sigma k)
        (S := centeredSampleCovarianceMatrix (n k) (X k ω))
        (hSigma_psd := hSigma_psd k) (hS_psd := hcentered_psd k ω)
        (hSigma_bound := hSigma_bound k)
      simpa [U, Fk] using h
    let K : ℂ → ℂ := fun z =>
      (gamma : ℂ)⁻¹ * ((z * v (-z))⁻¹ - 1)
    have hK_diff : DifferentiableOn ℂ K U := by
      intro z hz
      unfold K
      have hnegdiff : DifferentiableAt ℂ (fun w : ℂ => -w) z :=
        (differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).neg
      have hvneg : DifferentiableAt ℂ (fun w : ℂ => v (-w)) z := by
        have hvd := (hv_deriv_formula (-z) (hU_neg_domain z hz)).1
        exact hvd.comp z hnegdiff
      have hden : DifferentiableAt ℂ (fun w : ℂ => w * v (-w)) z :=
        (differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).mul hvneg
      have hden_ne : z * v (-z) ≠ 0 :=
        mul_ne_zero (hU_ne_zero z hz) (hU_ne z hz)
      have hinv : DifferentiableAt ℂ (fun w : ℂ => (w * v (-w))⁻¹) z :=
        hden.inv hden_ne
      exact ((hinv.sub_const (1 : ℂ)).const_mul ((gamma : ℂ)⁻¹)).differentiableWithinAt
    let c : ℂ := (lam : ℂ)
    let ρ : ℝ := r / 2
    have hρ_pos : 0 < ρ := by
      dsimp [ρ]
      linarith [hr_pos]
    have hcirc_im : ∀ θ : ℝ, (circleMap c ρ θ).im = ρ * Real.sin θ := by
      intro θ
      simp [circleMap, c, Complex.exp_im]
    have hsub_exc : {θ : ℝ | θ ∈ Set.uIoc 0 (2 * Real.pi) ∧ Real.sin θ = 0} ⊆
        ({Real.pi, 2 * Real.pi} : Set ℝ) := by
      intro θ hθ
      rcases hθ with ⟨hIoc, hsin⟩
      rw [Set.mem_uIoc] at hIoc
      have hIoc' : 0 < θ ∧ θ ≤ 2 * Real.pi := by
        rcases hIoc with h | h
        · exact h
        · exfalso
          linarith [h.1, h.2, Real.pi_pos]
      replace hIoc := hIoc'
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
      have hnpos_real : 0 < (n : ℝ) := by
        have hprod : 0 < (n : ℝ) * Real.pi := by linarith [hn, hIoc.1]
        by_contra hnonpos
        have hnle : (n : ℝ) ≤ 0 := le_of_not_gt hnonpos
        nlinarith [Real.pi_pos]
      have hnle_real : (n : ℝ) ≤ 2 := by
        have hprod : (n : ℝ) * Real.pi ≤ 2 * Real.pi := by linarith [hn, hIoc.2]
        by_contra hgt
        have hgt' : 2 < (n : ℝ) := lt_of_not_ge hgt
        nlinarith [Real.pi_pos]
      have hnpos_int : (0 : ℤ) < n := by exact_mod_cast hnpos_real
      have hnle_int : n ≤ 2 := by exact_mod_cast hnle_real
      have hn_cases : n = 1 ∨ n = 2 := by omega
      rcases hn_cases with rfl | rfl
      · left
        simpa using hn.symm
      · right
        simpa using hn.symm
    have hexc_null :
        volume {θ : ℝ | θ ∈ Set.uIoc 0 (2 * Real.pi) ∧ Real.sin θ = 0} = 0 := by
      have hpair : volume ({Real.pi, 2 * Real.pi} : Set ℝ) = 0 := by
        rw [Set.insert_eq, MeasureTheory.measure_union_null_iff]
        exact ⟨Real.volume_singleton, Real.volume_singleton⟩
      have hle :
          volume {θ : ℝ | θ ∈ Set.uIoc 0 (2 * Real.pi) ∧ Real.sin θ = 0} ≤
            volume ({Real.pi, 2 * Real.pi} : Set ℝ) :=
        measure_mono hsub_exc
      rw [hpair] at hle
      exact le_antisymm hle (zero_le _)
    have hae_im : ∀ᵐ θ : ℝ ∂volume,
        θ ∈ Set.uIoc 0 (2 * Real.pi) → (circleMap c ρ θ).im ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      have hset :
          {θ : ℝ | ¬ (θ ∈ Set.uIoc 0 (2 * Real.pi) → (circleMap c ρ θ).im ≠ 0)} =
          {θ : ℝ | θ ∈ Set.uIoc 0 (2 * Real.pi) ∧ Real.sin θ = 0} := by
        ext θ
        simp [hcirc_im, hρ_pos.ne']
      rw [hset]
      exact hexc_null
    have hρ_lt_r : ρ < r := by
      dsimp [ρ]
      linarith [hr_pos]
    have hclosed_sub : Metric.closedBall c ρ ⊆ U := by
      intro z hz
      have hdist : dist z c ≤ ρ := by simpa [Metric.mem_closedBall] using hz
      have hnorm : ‖z - (lam : ℂ)‖ ≤ ρ := by
        simpa [c, dist_eq_norm] using hdist
      exact lt_of_le_of_lt hnorm hρ_lt_r
    have hsphere_U : ∀ θ : ℝ, circleMap c ρ θ ∈ U := by
      intro θ
      have hm := circleMap_mem_sphere c (le_of_lt hρ_pos) θ
      have hdist : dist (circleMap c ρ θ) c = ρ := by
        rw [Metric.mem_sphere] at hm
        simpa [abs_of_pos hρ_pos] using hm
      exact hclosed_sub (by simpa [Metric.mem_closedBall] using le_of_eq hdist)
    have hcircle_dist : ∀ θ : ℝ, ‖circleMap c ρ θ - c‖ = ρ := by
      intro θ
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos]
    have hderiv_norm : ∀ θ : ℝ, ‖deriv (circleMap c ρ) θ‖ = ρ := by
      intro θ
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hρ_pos,
        Complex.norm_I, mul_one]
    have hderiv_cont : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ) := by
      have h := (continuous_circleMap 0 ρ).mul
        (continuous_const : Continuous fun _ : ℝ => Complex.I)
      simpa [deriv_circleMap] using h
    let Bbound : ℝ := (2 * C / lam) / ρ
    have hcircle_conv : ∀ (ω : Ω), ω ∈ Ω0 →
        Tendsto (fun k => circleIntegral
            (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • Fk k ω z) c ρ)
          atTop (𝓝 (circleIntegral
            (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • K z) c ρ)) := by
      intro ω hω
      have hpoint := (hprops ω hω).1
      let G : ℕ → ℝ → ℂ := fun k θ =>
        deriv (circleMap c ρ) θ *
          (((circleMap c ρ θ - c) ^ (2 : ℕ))⁻¹ *
            Fk k ω (circleMap c ρ θ))
      let Ginf : ℝ → ℂ := fun θ =>
        deriv (circleMap c ρ) θ *
          (((circleMap c ρ θ - c) ^ (2 : ℕ))⁻¹ *
            K (circleMap c ρ θ))
      change Tendsto (fun k => ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), Ginf θ))
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := 0) (b := 2 * Real.pi) (l := atTop)
        (f := Ginf) (F := G) (bound := fun _ => Bbound) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall (fun k => by
          have hcont : Continuous (G k) := by
            rw [continuous_iff_continuousAt]
            intro θ
            have hbase_cont : Continuous
                (fun τ : ℝ => circleMap c ρ τ - c) :=
              (continuous_circleMap c ρ).sub continuous_const
            have hbase := hbase_cont.continuousAt (x := θ)
            have hsq : ContinuousAt
                (fun τ : ℝ => (circleMap c ρ τ - c) ^ (2 : ℕ)) θ :=
              hbase.pow 2
            have hsq_ne : (circleMap c ρ θ - c) ^ (2 : ℕ) ≠ 0 := by
              have hne : circleMap c ρ θ - c ≠ 0 := by
                intro h0
                have hdist := hcircle_dist θ
                rw [h0, norm_zero] at hdist
                linarith [hρ_pos]
              exact pow_ne_zero 2 hne
            have hinvcont : ContinuousAt
                (fun τ : ℝ =>
                  ((circleMap c ρ τ - c) ^ (2 : ℕ))⁻¹) θ :=
              hsq.inv₀ hsq_ne
            have hFcontAt : ContinuousAt
                (fun τ : ℝ => Fk k ω (circleMap c ρ τ)) θ :=
              ((hfinite k ω).2.1 (circleMap c ρ θ)
                (hsphere_U θ)).continuousAt.comp
                ((continuous_circleMap c ρ).continuousAt (x := θ))
            have hmul := (hderiv_cont.continuousAt (x := θ)).mul
              (hinvcont.mul hFcontAt)
            simpa [G] using hmul
          exact hcont.aestronglyMeasurable)
      · exact Filter.Eventually.of_forall (fun k => by
          filter_upwards with θ hIoc
          have hzU := hsphere_U θ
          have hFb := (hfinite k ω).2.2.1
            (circleMap c ρ θ) hzU
          have hinvnorm :
              ‖(((circleMap c ρ θ - c) ^ (2 : ℕ))⁻¹)‖ = (ρ ^ (2 : ℕ))⁻¹ := by
            rw [norm_inv, norm_pow, hcircle_dist θ]
          calc
            ‖G k θ‖ = ‖deriv (circleMap c ρ) θ‖ *
                (‖(((circleMap c ρ θ - c) ^ (2 : ℕ))⁻¹)‖ *
                  ‖Fk k ω (circleMap c ρ θ)‖) := by
              simp [G, norm_mul, mul_assoc]
            _ = ρ * ((ρ ^ (2 : ℕ))⁻¹ *
                  ‖Fk k ω (circleMap c ρ θ)‖) := by
              rw [hderiv_norm, hinvnorm]
            _ ≤ ρ * ((ρ ^ (2 : ℕ))⁻¹ * (2 * C / lam)) := by
              gcongr
            _ = Bbound := by
              dsimp [Bbound]
              field_simp [hρ_pos.ne'])
      · exact continuous_const.intervalIntegrable 0 (2 * Real.pi)
      · filter_upwards [hae_im] with θ hθim hIoc
        have hdomθ : stieltjesDomain (circleMap c ρ θ) := Or.inl (hθim hIoc)
        have hFlim := hpoint _ hdomθ
        have hFlim' : Tendsto (fun k => Fk k ω (circleMap c ρ θ))
            atTop (𝓝 (K (circleMap c ρ θ))) := by
          simpa [Fk, K] using hFlim
        let q : ℂ := ((circleMap c ρ θ - c) ^ (2 : ℕ))⁻¹
        let rr : ℂ := deriv (circleMap c ρ) θ
        have hq : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
        have h1 := hq.mul hFlim'
        have hrr : Tendsto (fun _ : ℕ => rr) atTop (𝓝 rr) := tendsto_const_nhds
        have h2 := hrr.mul h1
        simpa [G, Ginf, q, rr, mul_assoc] using h2
    have hderiv_limit : ∀ (ω : Ω), ω ∈ Ω0 →
        Tendsto (fun k => ((ridgeSigmaTrace (Sigma k)
            (centeredSampleCovarianceMatrix (n k) (X k ω)) lam : ℝ) : ℂ))
          atTop (𝓝 (-(deriv K c))) := by
      intro ω hω
      have hcauchyF : ∀ k,
          deriv (Fk k ω) c =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            circleIntegral (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • Fk k ω z) c ρ := by
        intro k
        have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
          (U := U) hU_isopen (c := c) (w₀ := c) (R := ρ)
          (f := Fk k ω) hclosed_sub
          (fun z hz => ((hfinite k ω).2.1 z hz).differentiableWithinAt)
          (by simpa [Metric.mem_ball] using hρ_pos)
        exact h.symm
      have hcauchyK :
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            circleIntegral (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • K z) c ρ =
          deriv K c := by
        have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
          (U := U) hU_isopen (c := c) (w₀ := c) (R := ρ)
          (f := K) hclosed_sub hK_diff
          (by simpa [Metric.mem_ball] using hρ_pos)
        exact h
      let zc : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      have hzc : Tendsto (fun _ : ℕ => zc) atTop (𝓝 zc) := tendsto_const_nhds
      have hscaled := hzc.mul (hcircle_conv ω hω)
      have hderiv_lim : Tendsto (fun k => deriv (Fk k ω) c) atTop
          (𝓝 (deriv K c)) := by
        have hfun : (fun k => deriv (Fk k ω) c) =
            (fun k => zc * circleIntegral
              (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • Fk k ω z) c ρ) := by
          funext k
          simpa [zc, smul_eq_mul] using (hcauchyF k)
        rw [hfun]
        have hlimit_eq : zc * circleIntegral
            (fun z : ℂ => ((z - c) ^ (2 : ℕ))⁻¹ • K z) c ρ = deriv K c := by
          simpa [zc, smul_eq_mul] using hcauchyK
        rw [hlimit_eq] at hscaled
        exact hscaled
      have hnegridge : Tendsto
          (fun k => -((ridgeSigmaTrace (Sigma k)
            (centeredSampleCovarianceMatrix (n k) (X k ω)) lam : ℝ) : ℂ))
          atTop (𝓝 (deriv K c)) := by
        have hfun : (fun k => deriv (Fk k ω) c) =
            (fun k => -((ridgeSigmaTrace (Sigma k)
              (centeredSampleCovarianceMatrix (n k) (X k ω)) lam : ℝ) : ℂ)) := by
          funext k
          simpa [c] using (hfinite k ω).2.2.2
        rw [← hfun]
        exact hderiv_lim
      have hposridge :=
        (Continuous.tendsto continuous_neg (deriv K c)).comp hnegridge
      simpa [Function.comp_def] using hposridge
    have hv_real_of_pos : ∀ t : ℝ, 0 < t →
        v (-(t : ℂ)) = ((v (-(t : ℂ))).re : ℂ) := by
      intro t ht
      have hdomt : stieltjesDomain (-(t : ℂ)) := by
        apply Or.inr
        simpa using neg_lt_zero.mpr ht
      have h_ae_t : ∀ᵐ (l : ℝ) ∂(Fcomp : Measure ℝ),
          ((l : ℂ) - -(t : ℂ))⁻¹ = (((l + t)⁻¹ : ℝ) : ℂ) := by
        filter_upwards [hFcomp_support] with l hl
        have hsum : l + t ≠ 0 := by linarith
        have hsumc : (l : ℂ) - -(t : ℂ) = ↑(l + t) := by
          push_cast
          ring
        rw [hsumc]
        exact (Complex.ofReal_inv (l + t)).symm
      have hv_int_t : v (-(t : ℂ)) =
          ↑(∫ l : ℝ, (l + t)⁻¹ ∂(Fcomp : Measure ℝ)) := by
        rw [hv_measure _ hdomt]
        unfold stieltjesTransformComplex
        rw [integral_congr_ae h_ae_t]
        exact integral_ofReal
      have hv_re_t : (v (-(t : ℂ))).re =
          ∫ l : ℝ, (l + t)⁻¹ ∂(Fcomp : Measure ℝ) := by
        rw [hv_int_t]
        exact Complex.ofReal_re _
      conv_lhs => rw [hv_int_t]
      rw [hv_re_t]
    have hK_real : ∀ t : ℝ, 0 < t →
        K (t : ℂ) = ((kappaFromV gamma v t : ℝ) : ℂ) := by
      intro t ht
      have hvt := hv_real_of_pos t ht
      dsimp [K, kappaFromV]
      rw [hvt]
      simp [Complex.ofReal_inv, Complex.ofReal_mul]
    have hcU : c ∈ U := by
      dsimp [U, c]
      simp [hr_pos]
    have hK_at : DifferentiableAt ℂ K c :=
      hK_diff.differentiableAt (hU_isopen.mem_nhds hcU)
    have hK_has : HasDerivAt K (deriv K c) c := hK_at.hasDerivAt
    have hK_real_deriv : HasDerivAt (fun t : ℝ => (K (t : ℂ)).re)
        ((deriv K c).re) lam := by
      simpa [c] using hK_has.real_of_complex
    have hev_pos : ∀ᶠ t in 𝓝 lam, 0 < t := by
      have hball := Metric.ball_mem_nhds lam hlam
      filter_upwards [hball] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hlow := (abs_lt.mp ht).1
      linarith
    have hev_kappa : (fun t : ℝ => (K (t : ℂ)).re) =ᶠ[𝓝 lam]
        kappaFromV gamma v := by
      filter_upwards [hev_pos] with t ht
      rw [hK_real t ht]
      simp
    have hK_re_deriv : (deriv K c).re = deriv (kappaFromV gamma v) lam := by
      have hκ_has : HasDerivAt (kappaFromV gamma v) ((deriv K c).re) lam :=
        hK_real_deriv.congr_of_eventuallyEq hev_kappa.symm
      exact hκ_has.deriv.symm
    have hreal_limit : ∀ (ω : Ω), ω ∈ Ω0 →
        Tendsto (fun k => ridgeSigmaTrace (Sigma k)
          (centeredSampleCovarianceMatrix (n k) (X k ω)) lam)
          atTop (𝓝 (-(deriv (kappaFromV gamma v) lam))) := by
      intro ω hω
      have hcomp := (Complex.continuous_re.tendsto (-(deriv K c))).comp
        (hderiv_limit ω hω)
      have htarget : (-(deriv K c)).re =
          -(deriv (kappaFromV gamma v) lam) := by
        simp [Complex.neg_re, hK_re_deriv]
      simpa [Function.comp_def, htarget] using hcomp
    have hX_meas : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
        Measurable (fun ω => X k ω (g, i) j) := by
      intro k g i j
      have hfun : (fun ω => X k ω (g, i) j) =
          fun ω => ∑ l : Fin (p k), Z k ω (g, i) l *
            (Matrix.PosSemidef.sqrt (hSigma_psd k)) l j := by
        funext ω
        rw [hX_eq k ω]
        simp [Matrix.mul_apply]
      rw [hfun]
      exact Finset.measurable_sum _ (fun l hl =>
        (hZ_meas k g i l).mul_const _)
    have hdet_meas : ∀ {m : ℕ} (A : Ω → Matrix (Fin m) (Fin m) ℝ),
        (∀ i j, Measurable (fun ω => A ω i j)) →
        Measurable (fun ω => (A ω).det) := by
      intro m A hA
      have heq : (fun ω => (A ω).det) =
          fun ω => ∑ σ : Equiv.Perm (Fin m),
            Equiv.Perm.sign σ • ∏ i : Fin m, A ω (σ i) i := by
        funext ω
        rw [Matrix.det_apply]
      rw [heq]
      apply Finset.measurable_sum
      intro σ hσ
      have hprod : Measurable (fun ω => ∏ i : Fin m, A ω (σ i) i) :=
        Finset.measurable_prod _ (fun i hi => hA (σ i) i)
      exact hprod.const_smul (Equiv.Perm.sign σ)
    have hmean_meas : ∀ k (g : Fin 2) (j : Fin (p k)),
        Measurable (fun ω => twoClassSampleMean (X k ω) g j) := by
      intro k g j
      unfold twoClassSampleMean
      exact measurable_const.mul
        (Finset.measurable_sum _ (fun i hi => hX_meas k g i j))
    have hCov_meas : ∀ k (j l : Fin (p k)),
        Measurable (fun ω => centeredSampleCovarianceMatrix (n k) (X k ω) j l) := by
      intro k j l
      have heq : (fun ω => centeredSampleCovarianceMatrix (n k) (X k ω) j l) =
          fun ω => ((n k : ℝ)⁻¹) *
            ∑ g : Fin 2, ∑ i : Fin (n k / 2),
              (X k ω (g, i) j - twoClassSampleMean (X k ω) g j) *
                (X k ω (g, i) l - twoClassSampleMean (X k ω) g l) := by
        funext ω
        simp [centeredSampleCovarianceMatrix, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      rw [heq]
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro g hg
      apply Finset.measurable_sum
      intro i hi
      exact ((hX_meas k g i j).sub (hmean_meas k g j)).mul
        ((hX_meas k g i l).sub (hmean_meas k g l))
    let Acov : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω =>
      centeredSampleCovarianceMatrix (n k) (X k ω) +
        lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
    have hAcov_meas : ∀ k (j l : Fin (p k)),
        Measurable (fun ω => Acov k ω j l) := by
      intro k j l
      have heq : (fun ω => Acov k ω j l) =
          fun ω => centeredSampleCovarianceMatrix (n k) (X k ω) j l +
            (if j = l then lam else 0) := by
        funext ω
        simp [Acov, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      rw [heq]
      exact (hCov_meas k j l).add measurable_const
    have hAinv_meas : ∀ k (j l : Fin (p k)),
        Measurable (fun ω => (Acov k ω)⁻¹ j l) := by
      intro k j l
      have hdetA : Measurable (fun ω => (Acov k ω).det) :=
        hdet_meas (Acov k) (hAcov_meas k)
      let e : Fin (p k) → ℝ := Pi.single j (1 : ℝ)
      have hadj : Measurable (fun ω => (Acov k ω).adjugate j l) := by
        have hfun : (fun ω => (Acov k ω).adjugate j l) =
            fun ω => ((Acov k ω).updateRow l e).det := by
          funext ω
          rw [Matrix.adjugate_apply]
        rw [hfun]
        apply hdet_meas
        intro r c
        have hupd :
            (fun ω => (Acov k ω).updateRow l e r c) =
            fun ω => if r = l then e c else Acov k ω r c := by
          funext ω
          exact Matrix.updateRow_apply
        rw [hupd]
        by_cases hr : r = l
        · have hconst : (fun ω => if r = l then e c else Acov k ω r c) =
              fun _ => e c := by
            funext ω
            simp [hr]
          rw [hconst]
          exact measurable_const
        · have hsame : (fun ω => if r = l then e c else Acov k ω r c) =
              fun ω => Acov k ω r c := by
            funext ω
            simp [hr]
          rw [hsame]
          exact hAcov_meas k r c
      have hinv_eq : (fun ω => (Acov k ω)⁻¹ j l) =
          fun ω => ((Acov k ω).det)⁻¹ * (Acov k ω).adjugate j l := by
        funext ω
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
        simp [Matrix.smul_apply, smul_eq_mul]
      rw [hinv_eq]
      exact hdetA.inv.mul hadj
    have hmatmul_meas : ∀ {m n r : ℕ}
        (P : Ω → Matrix (Fin m) (Fin r) ℝ)
        (Q : Ω → Matrix (Fin r) (Fin n) ℝ),
        (∀ i j, Measurable (fun ω => P ω i j)) →
        (∀ i j, Measurable (fun ω => Q ω i j)) →
        ∀ i j, Measurable (fun ω => (P ω * Q ω) i j) := by
      intro m n r P Q hP hQ i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ (fun l hl => (hP i l).mul (hQ l j))
    have hridge_meas : ∀ k,
        Measurable (fun ω => ridgeSigmaTrace (Sigma k)
          (centeredSampleCovarianceMatrix (n k) (X k ω)) lam) := by
      intro k
      let Sfun : Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun _ => Sigma k
      have hP1 : ∀ i j : Fin (p k), Measurable
          (fun ω => (Sfun ω * (Acov k ω)⁻¹) i j) := by
        apply hmatmul_meas Sfun (fun ω => (Acov k ω)⁻¹)
        · intro i j
          exact measurable_const
        · intro i j
          exact hAinv_meas k i j
      have hP2 : ∀ i j : Fin (p k), Measurable
          (fun ω => ((Sfun ω * (Acov k ω)⁻¹) * (Acov k ω)⁻¹) i j) := by
        apply hmatmul_meas
          (fun ω => Sfun ω * (Acov k ω)⁻¹)
          (fun ω => (Acov k ω)⁻¹)
          hP1 (hAinv_meas k)
      have htrace : Measurable (fun ω =>
          Matrix.trace ((Sfun ω * (Acov k ω)⁻¹) * (Acov k ω)⁻¹)) := by
        simp only [Matrix.trace]
        exact Finset.measurable_sum _ (fun i hi => hP2 i i)
      have heq : (fun ω => ridgeSigmaTrace (Sigma k)
          (centeredSampleCovarianceMatrix (n k) (X k ω)) lam) =
          fun ω => (p k : ℝ)⁻¹ *
            Matrix.trace ((Sfun ω * (Acov k ω)⁻¹) * (Acov k ω)⁻¹) := by
        funext ω
        simp [ridgeSigmaTrace, Acov, Sfun]
      rw [heq]
      exact measurable_const.mul htrace
    have hTendsto_measurable : ∀ (u : ℕ → Ω → ℝ) (L : ℝ),
        (∀ k, Measurable (u k)) →
        MeasurableSet {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} := by
      intro u L hu
      have hcrit : {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} =
          ⋂ n : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
            {ω : Ω | |u k ω - L| < (1 : ℝ) / ((n : ℝ) + 1)} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro ht n
          have heps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rcases (Metric.tendsto_atTop.mp ht) _ heps with ⟨N, hN⟩
          refine ⟨N, fun k hk => ?_⟩
          have hd := hN k hk
          simpa [Real.dist_eq] using hd
        · intro h
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
          have hprod : 1 < (m : ℝ) * ε := by
            have hmul := mul_lt_mul_of_pos_left hm hε
            have hone : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
            calc
              1 = ε * (1 / ε) := hone.symm
              _ < ε * (m : ℝ) := hmul
              _ = (m : ℝ) * ε := by ring
          have hmpos : 0 < (m : ℝ) + 1 := by positivity
          have hrecip : 1 / ((m : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ hmpos]
            nlinarith
          rcases h m with ⟨N, hN⟩
          refine ⟨N, fun k hk => ?_⟩
          have hkbound := hN k hk
          have hlt := lt_trans hkbound hrecip
          simpa [Real.dist_eq] using hlt
      rw [hcrit]
      apply MeasurableSet.iInter
      intro n
      apply MeasurableSet.iUnion
      intro N
      apply MeasurableSet.iInter
      intro k
      apply MeasurableSet.iInter
      intro hk
      have hΔ : Measurable (fun ω : Ω => |u k ω - L|) :=
        ((hu k).sub measurable_const).abs
      exact measurableSet_lt hΔ measurable_const
    let u : ℕ → Ω → ℝ := fun k ω =>
      ridgeSigmaTrace (Sigma k)
        (centeredSampleCovarianceMatrix (n k) (X k ω)) lam
    let L : ℝ := -(deriv (kappaFromV gamma v) lam)
    have hu_meas : ∀ k, Measurable (u k) := by
      intro k
      exact hridge_meas k
    have hGood_meas :
        MeasurableSet {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} :=
      hTendsto_measurable u L hu_meas
    have hsub_good : Ω0 ⊆ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} := by
      intro ω hω
      exact hreal_limit ω hω
    have hgood_ge : (1 : ENNReal) ≤
        μ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} := by
      rw [← hΩ0]
      exact measure_mono hsub_good
    have hgood_le : μ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} ≤ 1 := by
      have hle : μ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} ≤
          μ (Set.univ : Set Ω) :=
        MeasureTheory.measure_mono (Set.subset_univ _)
      simpa using hle
    have hgood_one :
        μ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} = 1 :=
      le_antisymm hgood_le hgood_ge
    have hcompl_zero :
        μ {ω : Ω | ¬ Tendsto (fun k => u k ω) atTop (𝓝 L)} = 0 := by
      have hc : μ ({ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)}ᶜ) = 0 := by
        have hfin : μ {ω : Ω | Tendsto (fun k => u k ω) atTop (𝓝 L)} ≠ ⊤ := by
          rw [hgood_one]
          simp
        rw [MeasureTheory.measure_compl hGood_meas hfin]
        simp [hgood_one]
      simpa using hc
    rw [MeasureTheory.ae_iff]
    exact hcompl_zero
  · have hdom : stieltjesDomain (-(lam : ℂ)) := by
      apply Or.inr
      simpa using neg_lt_zero.mpr hlam
    have h_ae : ∀ᵐ (l : ℝ) ∂(Fcomp : Measure ℝ),
        ((l : ℂ) - -(lam : ℂ))⁻¹ = (((l + lam)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [hFcomp_support] with l hl
      have hsum : l + lam ≠ 0 := by linarith
      have hsumc : (l : ℂ) - -(lam : ℂ) = ↑(l + lam) := by
        push_cast
        ring
      rw [hsumc]
      exact (Complex.ofReal_inv (l + lam)).symm
    have hv_int : v (-(lam : ℂ)) =
        ↑(∫ l : ℝ, (l + lam)⁻¹ ∂(Fcomp : Measure ℝ)) := by
      rw [hv_measure _ hdom]
      unfold stieltjesTransformComplex
      rw [integral_congr_ae h_ae]
      exact integral_ofReal
    have hv_re : (v (-(lam : ℂ))).re =
        ∫ l : ℝ, (l + lam)⁻¹ ∂(Fcomp : Measure ℝ) := by
      rw [hv_int]
      exact Complex.ofReal_re _
    have hv_real : v (-(lam : ℂ)) = ((v (-(lam : ℂ))).re : ℂ) := by
      conv_lhs => rw [hv_int]
      rw [hv_re]
    let a : ℝ := (v (-(lam : ℂ))).re
    let b : ℝ := (deriv v (-(lam : ℂ))).re
    have hv_real_a : v (-(lam : ℂ)) = (a : ℂ) := hv_real
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hv_ne_zero
      rw [hv_real_a, ha0]
      norm_num
    obtain ⟨hvdiff, _⟩ := hv_deriv_formula (-(lam : ℂ)) hdom
    have hinner : HasDerivAt (fun z : ℂ => -z) (-1) (lam : ℂ) :=
      (hasDerivAt_id (lam : ℂ)).neg
    have hvderiv : HasDerivAt v (deriv v (-(lam : ℂ))) (-(lam : ℂ)) :=
      hvdiff.hasDerivAt
    have hcomp := hvderiv.comp (lam : ℂ) hinner
    have h_e : HasDerivAt (fun z : ℂ => v (-z)) (-(deriv v (-(lam : ℂ)))) (lam : ℂ) := by
      simpa [Function.comp_def] using hcomp
    have hg : HasDerivAt (fun t : ℝ => (v (-(t : ℂ))).re) (-b) lam := by
      have h := h_e.real_of_complex
      simpa [b] using h
    have htg : HasDerivAt (fun t : ℝ => t * (v (-(t : ℂ))).re) (a - lam * b) lam := by
      have h := (hasDerivAt_id lam).mul hg
      simpa [a, b] using h
    have hden_ne : lam * a ≠ 0 := mul_ne_zero (ne_of_gt hlam) ha_ne
    have hinv : HasDerivAt (fun t : ℝ => (t * (v (-(t : ℂ))).re)⁻¹)
        (-(a - lam * b) / (lam * a) ^ 2) lam :=
      htg.inv hden_ne
    have hsub : HasDerivAt
        (fun t : ℝ => (t * (v (-(t : ℂ))).re)⁻¹ - 1)
        (-(a - lam * b) / (lam * a) ^ 2) lam :=
      hinv.sub_const (1 : ℝ)
    have hkd : HasDerivAt
        (fun t : ℝ => gamma⁻¹ * ((t * (v (-(t : ℂ))).re)⁻¹ - 1))
        (gamma⁻¹ * (-(a - lam * b) / (lam * a) ^ 2)) lam :=
      hsub.const_mul gamma⁻¹
    have hkappa : HasDerivAt (kappaFromV gamma v)
        (gamma⁻¹ * (-(a - lam * b) / (lam * a) ^ 2)) lam := by
      unfold kappaFromV
      exact hkd
    have hq_re :
        ((v (-(lam : ℂ)) - (lam : ℂ) * deriv v (-(lam : ℂ))) /
          ((gamma : ℂ) * ((lam : ℂ) * v (-(lam : ℂ))) ^ 2)).re =
        (a - lam * b) / (gamma * (lam * a) ^ 2) := by
      rw [hv_real_a]
      have hden_cast :
          (gamma : ℂ) * ((lam : ℂ) * (a : ℂ)) ^ 2 =
          ((gamma * (lam * a) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hden_cast, Complex.div_ofReal]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, b]
    rw [hkappa.deriv, hq_re]
    have hgam_ne : gamma ≠ 0 := ne_of_gt h_gamma
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hgam_ne, hlam_ne, ha_ne]
  /- @proof-region region.root.11169ee47fc2 end -/

end Statlib.Imported
-- Main formalization revision c955f80795fc0524d44c0691

-- Main formalization revision c955f80795fc0524d44c0691ec6d3c40c71110211a666f6b088eba77dd279834

