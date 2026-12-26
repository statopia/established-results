import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2860269173_cc3f9016_6d648be7
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_770402997_cc774371_ef485037
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_77523132_367d7450_0c6c5e7f
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_979407892_3d680bdb_cad4e68a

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
theorem local_lipschitz_transport_identity_c696913a : ∀ (m : ℕ) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (hsol : SolvesTransportSource lam μ ξ v)
    (henergy : ∫⁻ r in Set.Icc (0 : ℝ) 1,
        (∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2 +
            (1 - lam) ^ 2 * euclidNormSq (v r x))
          ∂(μ r))
        ∂volume < ⊤)
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (hf_i : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal |f x| ∂(μ t) < ⊤)
    (hf_ii : ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ t) ∂volume < ⊤)
    (hf_iii : ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ t) ∂volume < ⊤),
    IntervalIntegrable
      (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace m, gradDotField f (v r) x ∂(μ r)) +
        lam * (∫ x : DataSpace m, f x * ξ r x ∂(μ r)))
      volume 0 1 ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∫ x : DataSpace m, f x ∂(μ t)) - (∫ x : DataSpace m, f x ∂(μ s)) =
        ∫ r in s..t,
          ((1 - lam) * (∫ x : DataSpace m, gradDotField f (v r) x ∂(μ r)) +
           lam * (∫ x : DataSpace m, f x * ξ r x ∂(μ r))) := by
  /- @proof-region region.target-node.session.cf73fa8d6bfd7dd1 begin -/
  intro m lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hsol henergy f hf_lip hf_i hf_ii hf_iii
  have hprob_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ r) ∧ μ r ≪ (volume : Measure (DataSpace m)) :=
    fun r hr => ⟨hprob r hr, hmu_ac r hr⟩
  have hcont_f : Continuous f := hf_lip.continuous
  let hfun : (DataSpace m → ℝ) → ℝ → ℝ := fun g r =>
    (1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
    lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r))
  have hmu_meas : ∀ (φ : DataSpace m → ℝ), Measurable φ →
      (∃ M : ℝ, ∀ x : DataSpace m, |φ x| ≤ M) →
      Measurable (fun r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} =>
        ∫ x : DataSpace m, φ x ∂(μ (r : ℝ))) :=
    transport_source_weak_time_measurability_cc774371 lam μ ξ v hprob hmu_ac hsol
  obtain ⟨C, hC, χ, hχ_smooth, hχ_bound, hχ_eq, hχ_supp, hχ_grad,
      hχ_lipcs, hconv_f, hconv_g⟩ :=
    locally_lipschitz_cutoff_approximation_cc3f9016 m μ hprob hmu_ac hmu_meas f hf_lip hf_ii hf_iii
  let fR : ℝ → DataSpace m → ℝ := fun R x => f x * χ R x
  have hdist_le_sqrt : ∀ x y : DataSpace m,
      dist x y ≤ Real.sqrt (euclidNormSq (x - y)) := by
    intro x y
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro a
    have hsingle : ((x - y) a) ^ 2 ≤ ∑ b : Fin m, ((x - y) b) ^ 2 := by
      exact Finset.single_le_sum (fun b _ => sq_nonneg ((x - y) b)) (Finset.mem_univ a)
    have hsqrt : |(x - y) a| ≤ Real.sqrt (∑ b : Fin m, ((x - y) b) ^ 2) := by
      rw [Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg (fun b _ => sq_nonneg ((x - y) b)))]
      simpa [sq_abs] using hsingle
    simpa [Real.dist_eq, euclidNormSq] using hsqrt
  have hlip_R : ∀ R : ℝ, 1 ≤ R →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : DataSpace m,
        |fR R x - fR R y| ≤ L * Real.sqrt (euclidNormSq (x - y)) := by
    intro R hR
    rcases hχ_lipcs R hR with ⟨K, hK, _⟩
    refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
    intro x y
    have hd := hK.dist_le_mul x y
    rw [Real.dist_eq] at hd
    calc
      |fR R x - fR R y| ≤ (K : ℝ) * dist x y := hd
      _ ≤ (K : ℝ) * Real.sqrt (euclidNormSq (x - y)) :=
        mul_le_mul_of_nonneg_left (hdist_le_sqrt x y) K.coe_nonneg
  have hident : ∀ R : ℝ, 1 ≤ R →
      IntervalIntegrable (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace m, gradDotField (fR R) (v r) x ∂(μ r)) +
        lam * (∫ x : DataSpace m, fR R x * ξ r x ∂(μ r))) volume (0 : ℝ) 1 ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        (∫ x : DataSpace m, fR R x ∂(μ t)) -
            (∫ x : DataSpace m, fR R x ∂(μ s)) =
          ∫ r in s..t,
            ((1 - lam) * (∫ x : DataSpace m, gradDotField (fR R) (v r) x ∂(μ r)) +
             lam * (∫ x : DataSpace m, fR R x * ξ r x ∂(μ r))) := by
    intro R hR
    rcases hχ_lipcs R hR with ⟨K, hK, hcs⟩
    exact smooth_compact_lipschitz_energy_identity_367d7450 m lam hlam0 hlam1 μ ξ v
      hprob hmu_ac hmeas hsol henergy (fR R) (hlip_R R hR) hcs
  have hInt_f : ∀ r ∈ Set.Icc (0 : ℝ) 1, Integrable f (μ r) := by
    intro r hr
    have hfin : HasFiniteIntegral f (μ r) :=
      (MeasureTheory.hasFiniteIntegral_iff_norm f).2 (by
        simpa [Real.norm_eq_abs] using hf_i r hr)
    exact ⟨hcont_f.aestronglyMeasurable, hfin⟩
  have hχ_event : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have hpoint_fR : ∀ x : DataSpace m,
      Tendsto (fun R : ℝ => fR R x) atTop (𝓝 (f x)) := by
    intro x
    have heq : ∀ᶠ R : ℝ in atTop, fR R x = f x := by
      rw [eventually_atTop]
      refine ⟨max 1 (Real.sqrt (euclidNormSq x)), ?_⟩
      intro R hR
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hsqrt : Real.sqrt (euclidNormSq x) ≤ R := le_trans (le_max_right _ _) hR
      have hnorm : euclidNormSq x ≤ R ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        have hnn : 0 ≤ ∑ a : Fin m, (x a) ^ 2 :=
          Finset.sum_nonneg (fun a _ => sq_nonneg (x a))
        simpa [Real.sq_sqrt hnn, euclidNormSq] using hsq
      have hχ1 : χ R x = 1 := hχ_eq R hR1 x hnorm
      simp [fR, hχ1]
    have hc : Tendsto (fun _ : ℝ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
    have heq' : (fun _ : ℝ => f x) =ᶠ[atTop] (fun R : ℝ => fR R x) := by
      filter_upwards [heq] with R hR
      exact hR.symm
    exact hc.congr' heq'
  have htend_slice : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun R : ℝ => ∫ x : DataSpace m, fR R x ∂(μ r)) atTop
        (𝓝 (∫ x : DataSpace m, f x ∂(μ r))) := by
    intro r hr
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x : DataSpace m => ‖f x‖) ?_ ?_ (hInt_f r hr).norm ?_
    · filter_upwards [hχ_event] with R hR
      have hcont_χ : Continuous (χ R) := (hχ_smooth R hR).1.continuous
      exact (hcont_f.mul hcont_χ).aestronglyMeasurable
    · filter_upwards [hχ_event] with R hR
      filter_upwards with x
      have hχb := hχ_bound R hR x
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [fR]
      rw [abs_mul, abs_of_nonneg hχb.1]
      calc
        |f x| * χ R x ≤ |f x| * 1 := mul_le_mul_of_nonneg_left hχb.2 (abs_nonneg _)
        _ = |f x| := mul_one _
    · filter_upwards with x
      exact hpoint_fR x
  have hbound_tend : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto (fun R : ℝ => (∫ x : DataSpace m, fR R x ∂(μ t)) -
          (∫ x : DataSpace m, fR R x ∂(μ s))) atTop
        (𝓝 ((∫ x : DataSpace m, f x ∂(μ t)) -
          (∫ x : DataSpace m, f x ∂(μ s)))) := by
    intro s t hs hst ht
    exact (htend_slice t ⟨le_trans hs hst, ht⟩).sub
      (htend_slice s ⟨hs, le_trans hst ht⟩)
  let hp : (DataSpace m → ℝ) → ℝ → ℝ := fun g r =>
    if lam = 1 then ∫ x : DataSpace m, g x * ξ r x ∂(μ r)
    else if lam = 0 then ∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)
    else (1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
      lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r))
  have hp_eq_split : ∀ (g : DataSpace m → ℝ) (r : ℝ), hp g r = hfun g r := by
    intro g r
    dsimp [hp, hfun]
    by_cases h1 : lam = 1
    · simp [h1]
    · by_cases h0 : lam = 0
      · simp [h1, h0]
      · simp [h1, h0]
  have hfilter : atTop ⊓ 𝓟 ({R : ℝ | 1 ≤ R}) = atTop := by
    exact inf_eq_left.mpr (le_principal_iff.mpr (eventually_ge_atTop 1))
  have hconv_f_at : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal)) := by
    simpa [fR, hfilter] using hconv_f
  have hconv_g_at : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal)) := by
    simpa [fR, hfilter] using hconv_g
  have hfin_f_event : ∀ᶠ R : ℝ in atTop,
      (∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume) < ⊤ := by
    filter_upwards [hconv_f_at.eventually
      (isOpen_Iio.mem_nhds (show (0 : ENNReal) < 1 by simp))] with R hR
    exact lt_of_lt_of_le hR le_top
  have hfin_g_event : ∀ᶠ R : ℝ in atTop,
      (∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume) < ⊤ := by
    filter_upwards [hconv_g_at.eventually
      (isOpen_Iio.mem_nhds (show (0 : ENNReal) < 1 by simp))] with R hR
    exact lt_of_lt_of_le hR le_top
  have hev_all : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧
      (∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume) < ⊤ ∧
      (∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume) < ⊤ := by
    filter_upwards [eventually_ge_atTop 1, hfin_f_event, hfin_g_event] with R h1 hf hg
    exact ⟨h1, hf, hg⟩
  rw [eventually_atTop] at hev_all
  obtain ⟨R0, hR0⟩ := hev_all
  let gR : ℝ → DataSpace m → ℝ := fun R => fR (max R R0)
  have hgR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (gR R) := by
    intro R hR
    have hR'1 : 1 ≤ max R R0 := le_trans hR (le_max_left R R0)
    rcases hχ_lipcs (max R R0) hR'1 with ⟨K, hK, _⟩
    exact hK.locallyLipschitz
  have hgR_diff_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((gR R x - f x) ^ 2) ∂(μ r) ∂volume < ⊤ := by
    intro R hR
    exact (hR0 (max R R0) (le_max_right R R0)).2.1
  have hgR_grad_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (gR R) x - gradVec f x)) ∂(μ r) ∂volume < ⊤ := by
    intro R hR
    exact (hR0 (max R R0) (le_max_right R R0)).2.2
  have hgR_diff_tendsto : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((gR R x - f x) ^ 2) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal)) := by
    have heq : (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume) =ᶠ[atTop]
        (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
          ∫⁻ x : DataSpace m, ENNReal.ofReal ((gR R x - f x) ^ 2) ∂(μ r) ∂volume) := by
      filter_upwards [eventually_ge_atTop R0] with R hR
      dsimp [gR]
      rw [max_eq_left hR]
    exact hconv_f_at.congr' heq
  have hgR_grad_tendsto : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (gR R) x - gradVec f x)) ∂(μ r) ∂volume)
      atTop (𝓝 (0 : ENNReal)) := by
    have heq : (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m, ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume) =ᶠ[atTop]
        (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
          ∫⁻ x : DataSpace m, ENNReal.ofReal
            (euclidNormSq (gradVec (gR R) x - gradVec f x)) ∂(μ r) ∂volume) := by
      filter_upwards [eventually_ge_atTop R0] with R hR
      dsimp [gR]
      rw [max_eq_left hR]
    exact hconv_g_at.congr' heq
  have hweighted_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x : DataSpace m, ENNReal.ofReal
        ((lam * ξ r x) ^ 2 + euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) ∂volume < ⊤ := by
    have hsmul_sq : ∀ (r : ℝ) (x : DataSpace m),
        euclidNormSq ((1 - lam) • v r x) = (1 - lam) ^ 2 * euclidNormSq (v r x) := by
      intro r x
      simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [Finset.mul_sum]
    simpa [hsmul_sq] using henergy
  have hgR_interval : ∀ R : ℝ, 1 ≤ R →
      IntervalIntegrable (fun r : ℝ => hp (gR R) r) volume (0 : ℝ) 1 := by
    intro R hR
    have hR'1 : 1 ≤ max R R0 := le_trans hR (le_max_left R R0)
    have hsplit_int := (hident (max R R0) hR'1).1
    refine hsplit_int.congr ?_
    intro r hr
    change hfun (gR R) r = hp (gR R) r
    exact (hp_eq_split (gR R) r).symm
  have hchild := weighted_pairing_split_integrable_tendsto_3d680bdb
    lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hsol hweighted_fin
    f hf_lip hf_ii hf_iii gR hgR_lip hgR_diff_fin hgR_grad_fin
    hgR_diff_tendsto hgR_grad_tendsto hgR_interval
  have hInt_hp : IntervalIntegrable (hp f) volume (0 : ℝ) 1 := by
    simpa [hp] using hchild.1
  have htend_hp : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto (fun R : ℝ => ∫ r in s..t, hp (gR R) r) atTop
        (𝓝 (∫ r in s..t, hp f r)) := by
    intro s t hs hst ht
    simpa [hp] using hchild.2 s t hs hst ht
  constructor
  · change IntervalIntegrable (hfun f) volume (0 : ℝ) 1
    refine hInt_hp.congr ?_
    intro r hr
    exact hp_eq_split f r
  · intro s t hs hst ht
    have hbound_g : Tendsto
        (fun R : ℝ => (∫ x : DataSpace m, gR R x ∂(μ t)) -
          (∫ x : DataSpace m, gR R x ∂(μ s))) atTop
        (𝓝 ((∫ x : DataSpace m, f x ∂(μ t)) -
          (∫ x : DataSpace m, f x ∂(μ s)))) := by
      have hbt := hbound_tend s t hs hst ht
      have heq : (fun R : ℝ => (∫ x : DataSpace m, fR R x ∂(μ t)) -
          (∫ x : DataSpace m, fR R x ∂(μ s))) =ᶠ[atTop]
          (fun R : ℝ => (∫ x : DataSpace m, gR R x ∂(μ t)) -
            (∫ x : DataSpace m, gR R x ∂(μ s))) := by
        filter_upwards [eventually_ge_atTop R0] with R hR
        dsimp [gR]
        rw [max_eq_left hR]
      exact hbt.congr' heq
    have hEq_g : ∀ᶠ R : ℝ in atTop,
        ((∫ x : DataSpace m, gR R x ∂(μ t)) -
            (∫ x : DataSpace m, gR R x ∂(μ s))) =
          ∫ r in s..t, hp (gR R) r := by
      filter_upwards [eventually_ge_atTop R0, eventually_ge_atTop (1 : ℝ)]
        with R hRR0 hR1
      have hEqR := (hident R hR1).2 s t hs hst ht
      have hg_eq : gR R = fR R := by
        dsimp [gR]
        rw [max_eq_left hRR0]
      calc
        ((∫ x : DataSpace m, gR R x ∂(μ t)) -
            (∫ x : DataSpace m, gR R x ∂(μ s)))
            = (∫ x : DataSpace m, fR R x ∂(μ t)) -
                (∫ x : DataSpace m, fR R x ∂(μ s)) := by rw [hg_eq]
        _ = ∫ r in s..t, hfun (fR R) r := hEqR
        _ = ∫ r in s..t, hp (gR R) r := by
          rw [show (fun r : ℝ => hfun (fR R) r) = (fun r : ℝ => hp (gR R) r) from by
            funext r
            rw [hg_eq]
            exact (hp_eq_split (fR R) r).symm]
    have hzero : Tendsto
        (fun R : ℝ => ((∫ x : DataSpace m, gR R x ∂(μ t)) -
            (∫ x : DataSpace m, gR R x ∂(μ s))) -
          (∫ r in s..t, hp (gR R) r)) atTop (𝓝 (0 : ℝ)) := by
      have heq0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop]
          (fun R : ℝ => ((∫ x : DataSpace m, gR R x ∂(μ t)) -
              (∫ x : DataSpace m, gR R x ∂(μ s))) -
            (∫ r in s..t, hp (gR R) r)) := by
        filter_upwards [hEq_g] with R hR
        simp [hR]
      exact tendsto_const_nhds.congr' heq0
    have hlim_diff : Tendsto
        (fun R : ℝ => ((∫ x : DataSpace m, gR R x ∂(μ t)) -
            (∫ x : DataSpace m, gR R x ∂(μ s))) -
          (∫ r in s..t, hp (gR R) r)) atTop
        (𝓝 (((∫ x : DataSpace m, f x ∂(μ t)) -
            (∫ x : DataSpace m, f x ∂(μ s))) -
          (∫ r in s..t, hp f r))) :=
      hbound_g.sub (htend_hp s t hs hst ht)
    have huniq := tendsto_nhds_unique hlim_diff hzero
    have hbound_eq_hp : (∫ x : DataSpace m, f x ∂(μ t)) -
        (∫ x : DataSpace m, f x ∂(μ s)) =
        ∫ r in s..t, hp f r := sub_eq_zero.mp huniq
    have hpint_eq : (∫ r in s..t, hp f r) = (∫ r in s..t, hfun f r) := by
      rw [show (fun r : ℝ => hp f r) = (fun r : ℝ => hfun f r) from
        funext (hp_eq_split f)]
    simpa [hfun] using hbound_eq_hp.trans hpint_eq
  /- @proof-region region.target-node.session.cf73fa8d6bfd7dd1 end -/

end Statlib.Imported

