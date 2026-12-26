import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes.Node_436061454_b10ea5f8_3289d026

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4

open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weighted_squared_resolvent_limit_5cedd9c2 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → ℕ) (hp : ∀ k, 0 < p k)
    (C : ℝ) (hC : 0 < C)
    (lam : ℝ) (hlam : 0 < lam)
    (S Sigma : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hS_meas : ∀ k i j, Measurable (fun ω => S k ω i j))
    (hSigma_meas : ∀ k i j, Measurable (fun ω => Sigma k ω i j))
    (hS_psd : ∀ k ω, (S k ω).PosSemidef)
    (hSigma_psd : ∀ k ω, (Sigma k ω).PosSemidef)
    (hSigma_bound : ∀ k ω i, (hSigma_psd k ω).isHermitian.eigenvalues i ≤ C)
    (κ : ℝ → ℝ) (hκ : DifferentiableAt ℝ κ lam)
    (J : Set ℝ) (hJ_open : IsOpen J) (hJ_ord : Set.OrdConnected J)
    (hJ_subset : J ⊆ Set.Ioi (0 : ℝ)) (hJ_mem : lam ∈ J)
    (hA_lim : ∀ t ∈ J, ∀ᵐ ω ∂μ,
      Tendsto (fun k =>
        (1 / (p k : ℝ)) *
          Matrix.trace (Sigma k ω *
            (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))
        atTop (𝓝 (κ t))),
    ∀ᵐ ω ∂μ,
      Tendsto (fun k =>
        (1 / (p k : ℝ)) *
          Matrix.trace (Sigma k ω *
            (((S k ω + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) *
             ((S k ω + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))))
        atTop (𝓝 (-(deriv κ lam))) := by
  /- @proof-region region.target-node.session.3276efc8747b4c0c begin -/
  intro Ω _ μ _ p hp C hC lam hlam S Sigma hS_meas hSigma_meas
    hS_psd hSigma_psd hSigma_bound κ hκ J hJ_open hJ_ord hJ_subset hJ_mem hA_lim
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hJ_open lam hJ_mem
  let δ : ℝ := min (r / 2) (lam / 2)
  have hδpos : 0 < δ := lt_min (half_pos hrpos) (half_pos hlam)
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrpos)
  have hδlam : δ ≤ lam / 2 := min_le_right _ _
  have hU_posdef : ∀ (k : ℕ) (ω : Ω) (t : ℝ), 0 < t →
      (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)).PosDef := by
    intro k ω t ht
    have hI : (t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)).PosDef := by
      exact Matrix.PosDef.smul (Matrix.PosDef.one) ht
    exact Matrix.PosDef.posSemidef_add (hS_psd k ω) hI
  have hU_unit : ∀ (k : ℕ) (ω : Ω) (t : ℝ), 0 < t →
      IsUnit (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)) := by
    intro k ω t ht
    exact Matrix.PosDef.isUnit (hU_posdef k ω t ht)
  have hT_deriv : ∀ (k : ℕ) (ω : Ω) (t : ℝ), 0 < t →
      HasDerivAt
        (fun s : ℝ => (S k ω + s • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)
        (-(((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) *
           ((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))) t := by
    intro k ω t ht
    let M := Matrix (Fin (p k)) (Fin (p k)) ℝ
    let U : ℝ → M := fun s => S k ω + s • (1 : M)
    let u : Mˣ := (hU_unit k ω t ht).unit
    have hu : (u : M) = U t := (hU_unit k ω t ht).unit_spec
    have hout : HasFDerivAt Ring.inverse
        (-((ContinuousLinearMap.mulLeftRight ℝ M) (↑u⁻¹)) (↑u⁻¹)) (U t) := by
      simpa [hu] using (hasFDerivAt_ringInverse (𝕜 := ℝ) (R := M) u)
    have hin : HasDerivAt U (1 : M) t := by
      dsimp [U]
      have h0 : HasDerivAt (fun s : ℝ => s • (1 : M)) (1 : M) t := by
        simpa using (hasDerivAt_id t).smul_const (1 : M)
      exact HasDerivAt.const_add (S k ω) h0
    have hcomp := hout.comp_hasDerivAt t hin
    simpa [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit,
      ContinuousLinearMap.mulLeftRight_apply, M, U, u, hu] using hcomp
  have hA_deriv : ∀ (k : ℕ) (ω : Ω) (t : ℝ), 0 < t →
      HasDerivAt
        (fun s : ℝ => (1 / (p k : ℝ)) *
          Matrix.trace (Sigma k ω *
            (S k ω + s • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))
        (-((1 / (p k : ℝ)) *
          Matrix.trace (Sigma k ω *
            (((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) *
             ((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))))) t := by
    intro k ω t ht
    let M := Matrix (Fin (p k)) (Fin (p k)) ℝ
    let traceCLM : M →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin (p k)) ℝ ℝ).toContinuousLinearMap
    let mulCLM : M →L[ℝ] M :=
      ContinuousLinearMap.mulLeftRight ℝ M (Sigma k ω) (1 : M)
    let L : M →L[ℝ] ℝ := (1 / (p k : ℝ)) • (traceCLM.comp mulCLM)
    have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hT_deriv k ω t ht)
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.traceLinearMap_apply, smul_eq_mul, M, L, traceCLM, mulCLM] using hcomp
  let Ak : (k : ℕ) → Ω → ℝ → ℝ := fun k ω t =>
    (1 / (p k : ℝ)) * Matrix.trace (Sigma k ω *
      (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)
  let Bk : (k : ℕ) → Ω → ℝ → ℝ := fun k ω t =>
    (1 / (p k : ℝ)) * Matrix.trace (Sigma k ω *
      (((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) *
       ((S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)))
  have hUniform : ∀ (k : ℕ) (ω : Ω) (s : ℝ), s ≠ lam → |s - lam| < δ →
      |Bk k ω lam + (Ak k ω s - Ak k ω lam) / (s - lam)|
        ≤ ((2 * C) / (lam / 2) ^ 3) * |s - lam| := by
    intro k ω s hsne hsdist
    let m : ℝ := lam / 2
    let Mconst : ℝ := (2 * C) / m ^ 3
    let f : ℝ → ℝ := Ak k ω
    let g : ℝ → ℝ := Bk k ω
    have hm : 0 < m := by dsimp [m]; exact half_pos hlam
    have hs_gt_m : m < s := by
      dsimp [m]
      linarith [neg_abs_le (s - lam), hsdist, hδlam]
    have hdep := uniform_resolvent_trace_derivative_bounds_b10ea5f8
      (p k) (hp k) C hC (S k ω) (Sigma k ω)
      (hS_psd k ω) (hSigma_psd k ω) (hSigma_bound k ω)
    rcases hdep with ⟨_, hBdiff, hBbound⟩
    have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) := by
      simpa [g, Bk] using hBdiff
    have hg_bound : ∀ x, 0 < x → |deriv g x| ≤ (2 * C) / x ^ 3 := by
      intro x hx
      simpa [g, Bk] using (hBbound x hx).2
    have hf_deriv : ∀ x, 0 < x → HasDerivAt f (-g x) x := by
      intro x hx
      simpa [f, g, Ak, Bk] using hA_deriv k ω x hx
    have hg_diff_Ici : ∀ x ∈ Set.Ici m, DifferentiableAt ℝ g x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hm hx
      exact hg_diff.differentiableAt (isOpen_Ioi.mem_nhds hxpos)
    have hg_deriv_Ici : ∀ x ∈ Set.Ici m, ‖deriv g x‖ ≤ Mconst := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hm hx
      have hxpow : m ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (le_of_lt hm) hx 3
      have hdiv : (2 * C) / x ^ 3 ≤ Mconst := by
        dsimp [Mconst]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hm 3) hxpow
      rw [Real.norm_eq_abs]
      exact le_trans (hg_bound x hxpos) hdiv
    have h_g_lip : ∀ x ∈ Set.Ici m, ∀ y ∈ Set.Ici m,
        |g y - g x| ≤ Mconst * |y - x| := by
      intro x hx y hy
      have h := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := g) hg_diff_Ici hg_deriv_Ici (convex_Ici m) hx hy
      simpa [Real.norm_eq_abs] using h
    have hlam_gt_m : m < lam := by
      dsimp [m]; linarith [hlam]
    have hlam_mem : lam ∈ Set.Ici m := le_of_lt hlam_gt_m
    have hs_mem : s ∈ Set.Ici m := le_of_lt hs_gt_m
    have hM_nonneg : 0 ≤ Mconst := by
      dsimp [Mconst]; positivity
    rcases lt_or_gt_of_ne hsne with hsl | hls
    · have hcontA : ContinuousOn f (Set.Icc s lam) := by
        intro x hx
        have hxpos : 0 < x := by linarith [hm, hs_gt_m, hx.1]
        exact (hf_deriv x hxpos).continuousAt.continuousWithinAt
      have hdiffA : ∀ x ∈ Set.Ioo s lam, HasDerivAt f (-g x) x := by
        intro x hx
        exact hf_deriv x (by linarith [hm, hs_gt_m, hx.1])
      obtain ⟨c, hc, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope f (fun x => -g x) hsl hcontA hdiffA
      have hc_mem : c ∈ Set.Ici m := by
        have : m < c := lt_trans hs_gt_m hc.1
        exact le_of_lt this
      have hlip := h_g_lip lam hlam_mem c hc_mem
      have hcdist : |c - lam| ≤ |s - lam| := by
        rw [abs_of_nonpos (by linarith [hc.2]), abs_of_nonpos (by linarith)]
        linarith [hc.1]
      have hquot : (f s - f lam) / (s - lam) = -g c := by
        rw [hc_eq]
        have h1 : s - lam ≠ 0 := sub_ne_zero.mpr hsne
        have h2 : lam - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsne)
        field_simp [h1, h2]
        ring
      have hmain : |g lam + (f s - f lam) / (s - lam)| ≤ Mconst * |s - lam| := by
        rw [hquot]
        have hneg : g lam + -g c = -(g c - g lam) := by ring
        rw [hneg, abs_neg]
        exact le_trans hlip (mul_le_mul_of_nonneg_left hcdist hM_nonneg)
      simpa [f, g, Mconst, m] using hmain
    · have hcontA : ContinuousOn f (Set.Icc lam s) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hlam hx.1
        exact (hf_deriv x hxpos).continuousAt.continuousWithinAt
      have hdiffA : ∀ x ∈ Set.Ioo lam s, HasDerivAt f (-g x) x := by
        intro x hx
        exact hf_deriv x (lt_trans hlam hx.1)
      obtain ⟨c, hc, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope f (fun x => -g x) hls hcontA hdiffA
      have hc_mem : c ∈ Set.Ici m := by
        have : m < c := by linarith [hlam_gt_m, hc.1]
        exact le_of_lt this
      have hlip := h_g_lip lam hlam_mem c hc_mem
      have hcdist : |c - lam| ≤ |s - lam| := by
        rw [abs_of_nonneg (by linarith [hc.1]),
          abs_of_nonneg (by linarith)]
        linarith [hc.2]
      have hquot : (f s - f lam) / (s - lam) = -g c := hc_eq.symm
      have hmain : |g lam + (f s - f lam) / (s - lam)| ≤ Mconst * |s - lam| := by
        rw [hquot]
        have hneg : g lam + -g c = -(g c - g lam) := by ring
        rw [hneg, abs_neg]
        exact le_trans hlip (mul_le_mul_of_nonneg_left hcdist hM_nonneg)
      simpa [f, g, Mconst, m] using hmain
  have h_ae_q : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ J →
      Tendsto (fun k => Ak k ω (q : ℝ)) atTop (𝓝 (κ (q : ℝ))) := by
    rw [MeasureTheory.ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ J
    · filter_upwards [hA_lim (q : ℝ) hq] with ω hω
      exact fun _ => by simpa [Ak] using hω
    · exact Filter.Eventually.of_forall (fun ω h => (hq h).elim)
  have h_ae_base : ∀ᵐ ω ∂μ,
      Tendsto (fun k => Ak k ω lam) atTop (𝓝 (κ lam)) ∧
      (∀ q : ℚ, (q : ℝ) ∈ J →
        Tendsto (fun k => Ak k ω (q : ℝ)) atTop (𝓝 (κ (q : ℝ)))) := by
    filter_upwards [hA_lim lam hJ_mem, h_ae_q] with ω hlamω hqω
    refine ⟨?_, ?_⟩
    · simpa [Ak] using hlamω
    · exact hqω
  filter_upwards [h_ae_base] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; linarith
  let Mconst : ℝ := (2 * C) / (lam / 2) ^ 3
  have hMpos : 0 < Mconst := by dsimp [Mconst]; positivity
  have hderiv_tendsto := hasDerivAt_iff_tendsto_slope_zero.mp hκ.hasDerivAt
  have hev_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      t ≠ 0 → dist (t⁻¹ • (κ (lam + t) - κ lam)) (deriv κ lam) < η := by
    have hb := hderiv_tendsto.eventually (Metric.ball_mem_nhds (deriv κ lam) hη)
    have hb' := eventually_nhdsWithin_iff.mp hb
    simpa [Metric.mem_ball] using hb'
  obtain ⟨δκ, hδκpos, hδκ⟩ := Metric.eventually_nhds_iff.mp hev_deriv
  let ρ : ℝ := min δ (min δκ (η / Mconst))
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hδpos (lt_min hδκpos (div_pos hη hMpos))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρδκ : ρ ≤ δκ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρη : ρ ≤ η / Mconst := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show lam < lam + ρ by linarith)
  have hhpos : 0 < (q : ℝ) - lam := by linarith
  have hhltρ : (q : ℝ) - lam < ρ := by linarith
  have hhabs : |(q : ℝ) - lam| = (q : ℝ) - lam := abs_of_pos hhpos
  have hhδ : |(q : ℝ) - lam| < δ := by
    rw [hhabs]
    exact lt_of_lt_of_le hhltρ hρδ
  have hhδκ : |(q : ℝ) - lam| < δκ := by
    rw [hhabs]
    exact lt_of_lt_of_le hhltρ hρδκ
  have hq_ball : (q : ℝ) ∈ Metric.ball lam r := by
    rw [Metric.mem_ball, Real.dist_eq, hhabs]
    exact lt_trans (lt_of_lt_of_le hhltρ hρδ) hδr
  have hqJ : (q : ℝ) ∈ J := hrsub hq_ball
  have hclose_q :
      |(κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) - deriv κ lam| < η := by
    have hdist0 : dist ((q : ℝ) - lam) 0 < δκ := by
      rw [Real.dist_eq]
      simpa using hhδκ
    have hd := hδκ hdist0 (ne_of_gt hhpos)
    have hlamadd : lam + ((q : ℝ) - lam) = (q : ℝ) := by ring
    simpa [Real.dist_eq, div_eq_inv_mul, hlamadd, smul_eq_mul] using hd
  have hMh_lt : Mconst * |(q : ℝ) - lam| < η := by
    have hratio : (q : ℝ) - lam < η / Mconst := lt_of_lt_of_le hhltρ hρη
    rw [hhabs]
    calc
      Mconst * ((q : ℝ) - lam) < Mconst * (η / Mconst) :=
        mul_lt_mul_of_pos_left hratio hMpos
      _ = η := by field_simp [ne_of_gt hMpos]
  let tol : ℝ := η * ((q : ℝ) - lam) / 2
  have htolpos : 0 < tol := by dsimp [tol]; positivity
  obtain ⟨Nq, hNq⟩ :=
    (Metric.tendsto_atTop.mp (hω.2 q hqJ)) tol htolpos
  obtain ⟨Nlam, hNlam⟩ :=
    (Metric.tendsto_atTop.mp hω.1) tol htolpos
  refine ⟨max Nq Nlam, ?_⟩
  intro k hk
  have hkq : Nq ≤ k := le_trans (le_max_left _ _) hk
  have hkl : Nlam ≤ k := le_trans (le_max_right _ _) hk
  have hqerr : |Ak k ω (q : ℝ) - κ (q : ℝ)| < tol := by
    simpa [Real.dist_eq] using hNq k hkq
  have hlerr : |Ak k ω lam - κ lam| < tol := by
    simpa [Real.dist_eq] using hNlam k hkl
  have hnum_lt :
      |(Ak k ω (q : ℝ) - κ (q : ℝ)) - (Ak k ω lam - κ lam)|
        < η * ((q : ℝ) - lam) := by
    have htri : |(Ak k ω (q : ℝ) - κ (q : ℝ)) - (Ak k ω lam - κ lam)|
        ≤ |Ak k ω (q : ℝ) - κ (q : ℝ)| + |Ak k ω lam - κ lam| := by
      calc
        |(Ak k ω (q : ℝ) - κ (q : ℝ)) - (Ak k ω lam - κ lam)|
            = |(Ak k ω (q : ℝ) - κ (q : ℝ)) + -(Ak k ω lam - κ lam)| := by ring_nf
        _ ≤ |Ak k ω (q : ℝ) - κ (q : ℝ)| + |-(Ak k ω lam - κ lam)| := abs_add_le _ _
        _ = |Ak k ω (q : ℝ) - κ (q : ℝ)| + |Ak k ω lam - κ lam| := by rw [abs_neg]
    have h2tol : (2 : ℝ) * tol = η * ((q : ℝ) - lam) := by dsimp [tol]; ring
    linarith
  have hquot_close :
      |(Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam) -
        (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)| < η := by
    have hquot_alg :
        (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam) -
          (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)
          = ((Ak k ω (q : ℝ) - κ (q : ℝ)) - (Ak k ω lam - κ lam)) /
            ((q : ℝ) - lam) := by
      field_simp [ne_of_gt hhpos]
      ring
    rw [hquot_alg, abs_div, abs_of_pos hhpos]
    have hdiv := div_lt_div_of_pos_right hnum_lt hhpos
    have hrhs : η * ((q : ℝ) - lam) / ((q : ℝ) - lam) = η := by
      field_simp [ne_of_gt hhpos]
    simpa [hrhs] using hdiv
  have hunif := hUniform k ω (q : ℝ) (ne_of_gt hq_gt) hhδ
  have hunif_lt :
      |Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)| < η := by
    refine lt_of_le_of_lt hunif ?_
    simpa [Mconst] using hMh_lt
  have h2 : |((κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)) -
      ((Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam))| < η := by
    rw [abs_sub_comm]
    exact hquot_close
  have h3 : |deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)| < η := by
    rw [abs_sub_comm]
    exact hclose_q
  have hfinal_abs :
      |Bk k ω lam - (-(deriv κ lam))| < ε := by
    have htri :
        |Bk k ω lam + deriv κ lam|
          ≤ |Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)|
            + |(κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
                (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)|
            + |deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)| := by
      have heq :
          Bk k ω lam + deriv κ lam =
            (Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)) +
              ((κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
                (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)) +
              (deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)) := by
        ring
      calc
        |Bk k ω lam + deriv κ lam|
            = |(Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)) +
                ((κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
                  (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)) +
                (deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam))| := by
              rw [heq]
        _ ≤ |(Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)) +
              ((κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
                (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam))| +
            |deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)| := abs_add_le _ _
        _ ≤ (|Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)| +
              |(κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
                (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam)|) +
            |deriv κ lam - (κ (q : ℝ) - κ lam) / ((q : ℝ) - lam)| := by
          have hle := abs_add_le
            (Bk k ω lam + (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam))
            ((κ (q : ℝ) - κ lam) / ((q : ℝ) - lam) -
              (Ak k ω (q : ℝ) - Ak k ω lam) / ((q : ℝ) - lam))
          linarith
    have hsum : |Bk k ω lam + deriv κ lam| < η + η + η := by
      linarith
    have hε : η + η + η = ε := by dsimp [η]; ring
    have hlt : |Bk k ω lam + deriv κ lam| < ε := by simpa [hε] using hsum
    simpa [sub_neg_eq_add] using hlt
  simpa [Real.dist_eq, Bk, sub_neg_eq_add] using hfinal_abs
  /- @proof-region region.target-node.session.3276efc8747b4c0c end -/

end Statlib.Imported

