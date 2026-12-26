import Lean
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Vocabulary
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Base

namespace PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem truncation_eventual_positivity_and_tau_3e508c4a : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_memLp : ∀ p : UpperTriIndex, MemLp (upperTriX ε p) (4 : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex,
      ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = σ ^ 2),
    ∃ L0 : ℕ,
      (∀ L : ℕ, L0 ≤ L → 0 < sL μ ε L) ∧
      Tendsto (fun L : ℕ => tauL μ ε σ L) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.317d7cc8ba39c1fc begin -/
  intro Ω _ μ _ σ hσ ε hε_meas hε_memLp hε_mean hε_second
  classical
  let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
  let X : Ω → ℝ := fun ω => ε 0 1 ω
  have hX_meas : Measurable X := by
    simpa [X, upperTriX] using hε_meas p0
  have hX4 : MemLp X (4 : ENNReal) μ := by
    simpa [X, upperTriX] using hε_memLp p0
  have hXmean : ∫ ω, X ω ∂μ = 0 := by
    simpa [X, upperTriX] using hε_mean p0
  have hXsecond : ∫ ω, (X ω) ^ 2 ∂μ = σ ^ 2 := by
    simpa [X, upperTriX] using hε_second p0
  have hX2 : MemLp X (2 : ENNReal) μ :=
    hX4.mono_exponent (by norm_num)
  have hX_int : Integrable X μ := hX2.integrable (by norm_num)
  have hX_sq_int : Integrable (fun ω => (X ω) ^ 2) μ := hX2.integrable_sq
  have htrunc_meas : ∀ L : ℕ, Measurable (truncBasis L) := by
    intro L
    unfold truncBasis
    exact Measurable.ite
      (measurableSet_le (continuous_abs.measurable) (measurable_const (a := (L : ℝ))))
      measurable_id measurable_const
  have hY_meas : ∀ L : ℕ, Measurable (fun ω => truncBasis L (X ω)) := by
    intro L
    exact (htrunc_meas L).comp hX_meas
  have htrunc_abs_le : ∀ (L : ℕ) (x : ℝ), |truncBasis L x| ≤ |x| := by
    intro L x
    unfold truncBasis
    by_cases h : |x| ≤ (L : ℝ) <;> simp [h, abs_nonneg]
  have htrunc_lim : ∀ x : ℝ,
      Tendsto (fun L : ℕ => truncBasis L x) atTop (𝓝 x) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    have hev : ∀ᶠ L : ℕ in atTop, truncBasis L x = x := by
      refine eventually_atTop.mpr ⟨N, ?_⟩
      intro L hL
      have hLN : |x| ≤ (L : ℝ) := by
        have : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      simp [truncBasis, hLN]
    have hev' : (fun _ : ℕ => x) =ᶠ[atTop] (fun L : ℕ => truncBasis L x) :=
      hev.mono fun _ h => h.symm
    exact tendsto_const_nhds.congr' hev'
  have hY_int : ∀ L : ℕ, Integrable (fun ω => truncBasis L (X ω)) μ := by
    intro L
    refine hX_int.abs.mono' (hY_meas L).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    intro ω
    simpa [Real.norm_eq_abs] using htrunc_abs_le L (X ω)
  have hYsq_int : ∀ L : ℕ,
      Integrable (fun ω => (truncBasis L (X ω)) ^ 2) μ := by
    intro L
    refine hX_sq_int.mono' ?_ ?_
    · have hmul : Measurable
          (fun ω => truncBasis L (X ω) * truncBasis L (X ω)) :=
        (hY_meas L).mul (hY_meas L)
      simpa [pow_two] using hmul.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hpow := pow_le_pow_left₀ (abs_nonneg (truncBasis L (X ω)))
        (htrunc_abs_le L (X ω)) 2
      simpa [sq_abs] using hpow
  have hXY_int : ∀ L : ℕ,
      Integrable (fun ω => X ω * truncBasis L (X ω)) μ := by
    intro L
    refine hX_sq_int.mono' ?_ ?_
    · exact (hX_meas.mul (hY_meas L)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro ω
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs (X ω)]
      have h := mul_le_mul_of_nonneg_left (htrunc_abs_le L (X ω))
        (abs_nonneg (X ω))
      simpa [pow_two] using h
  have hm_tend : Tendsto (fun L : ℕ => truncMean μ ε L) atTop (𝓝 (0 : ℝ)) := by
    have hint : Tendsto (fun L : ℕ => ∫ ω, truncBasis L (X ω) ∂μ) atTop
        (𝓝 (∫ ω, X ω ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ω => |X ω|) ?_ ?_ ?_ ?_
      · intro L
        exact (hY_meas L).aestronglyMeasurable
      · exact hX_int.abs
      · intro L
        refine Filter.Eventually.of_forall ?_
        intro ω
        simpa [Real.norm_eq_abs] using htrunc_abs_le L (X ω)
      · exact Filter.Eventually.of_forall fun ω => htrunc_lim (X ω)
    simpa [truncMean, X, hXmean] using hint
  have hY_integral_tend : Tendsto
      (fun L : ℕ => ∫ ω, truncBasis L (X ω) ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa [X, hXmean] using
      (show Tendsto (fun L : ℕ => ∫ ω, truncBasis L (X ω) ∂μ) atTop
        (𝓝 (∫ ω, X ω ∂μ)) from by
          refine MeasureTheory.tendsto_integral_of_dominated_convergence
            (fun ω => |X ω|) ?_ ?_ ?_ ?_
          · intro L
            exact (hY_meas L).aestronglyMeasurable
          · exact hX_int.abs
          · intro L
            refine Filter.Eventually.of_forall ?_
            intro ω
            simpa [Real.norm_eq_abs] using htrunc_abs_le L (X ω)
          · exact Filter.Eventually.of_forall fun ω => htrunc_lim (X ω))
  have hYsq_tend : Tendsto
      (fun L : ℕ => ∫ ω, (truncBasis L (X ω)) ^ 2 ∂μ) atTop
      (𝓝 (σ ^ 2)) := by
    have hint : Tendsto
        (fun L : ℕ => ∫ ω, (truncBasis L (X ω)) ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, (X ω) ^ 2 ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ω => (X ω) ^ 2) ?_ hX_sq_int ?_ ?_
      · intro L
        have hmul : Measurable
            (fun ω => truncBasis L (X ω) * truncBasis L (X ω)) :=
          (hY_meas L).mul (hY_meas L)
        simpa [pow_two] using hmul.aestronglyMeasurable
      · intro L
        refine Filter.Eventually.of_forall ?_
        intro ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hpow := pow_le_pow_left₀ (abs_nonneg (truncBasis L (X ω)))
          (htrunc_abs_le L (X ω)) 2
        simpa [sq_abs] using hpow
      · exact Filter.Eventually.of_forall fun ω =>
          (htrunc_lim (X ω)).pow 2
    simpa [hXsecond] using hint
  have hXY_tend : Tendsto
      (fun L : ℕ => ∫ ω, X ω * truncBasis L (X ω) ∂μ) atTop
      (𝓝 (σ ^ 2)) := by
    have hint : Tendsto
        (fun L : ℕ => ∫ ω, X ω * truncBasis L (X ω) ∂μ) atTop
        (𝓝 (∫ ω, (X ω) ^ 2 ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ω => (X ω) ^ 2) ?_ hX_sq_int ?_ ?_
      · intro L
        exact (hX_meas.mul (hY_meas L)).aestronglyMeasurable
      · intro L
        refine Filter.Eventually.of_forall ?_
        intro ω
        change ‖X ω * truncBasis L (X ω)‖ ≤ X ω ^ 2
        rw [Real.norm_eq_abs, abs_mul, ← sq_abs (X ω)]
        have h := mul_le_mul_of_nonneg_left (htrunc_abs_le L (X ω))
          (abs_nonneg (X ω))
        simpa [pow_two] using h
      · refine Filter.Eventually.of_forall ?_
        intro ω
        simpa [pow_two] using (htrunc_lim (X ω)).const_mul (X ω)
    simpa [hXsecond] using hint
  have hsLsquared_tend : Tendsto (fun L : ℕ => sLsquared μ ε L) atTop
      (𝓝 (σ ^ 2)) := by
    have hexpand : ∀ L : ℕ,
        sLsquared μ ε L =
          (∫ ω, (truncBasis L (X ω)) ^ 2 ∂μ)
            - 2 * truncMean μ ε L * (∫ ω, truncBasis L (X ω) ∂μ)
            + (truncMean μ ε L) ^ 2 := by
      intro L
      set m : ℝ := truncMean μ ε L
      set Y : Ω → ℝ := fun ω => truncBasis L (X ω)
      have hYsq : Integrable (fun ω => (Y ω) ^ 2) μ := hYsq_int L
      have hlin : Integrable (fun ω => (2 * m) * Y ω) μ :=
        (hY_int L).const_mul (2 * m)
      have hconst : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const (m ^ 2)
      have h1 : Integrable (fun ω => (Y ω) ^ 2 - (2 * m) * Y ω) μ :=
        hYsq.sub hlin
      have h2 : Integrable
          (fun ω => (Y ω) ^ 2 - (2 * m) * Y ω + m ^ 2) μ :=
        h1.add hconst
      have hpoint : (fun ω => (epsHat μ ε L (X ω)) ^ 2) =
          fun ω => (Y ω) ^ 2 - (2 * m) * Y ω + m ^ 2 := by
        funext ω
        simp [Y, m, epsHat, X]
        ring
      calc
        sLsquared μ ε L = ∫ ω, (epsHat μ ε L (X ω)) ^ 2 ∂μ := by
          simp [sLsquared, X]
        _ = ∫ ω, ((Y ω) ^ 2 - (2 * m) * Y ω + m ^ 2) ∂μ := by
          rw [hpoint]
        _ = ∫ ω, ((Y ω) ^ 2 - (2 * m) * Y ω) ∂μ
              + ∫ ω, m ^ 2 ∂μ := by
          rw [integral_add h1 hconst]
        _ = (∫ ω, (Y ω) ^ 2 ∂μ - ∫ ω, (2 * m) * Y ω ∂μ)
              + ∫ ω, m ^ 2 ∂μ := by
          rw [integral_sub hYsq hlin]
        _ = (∫ ω, (Y ω) ^ 2 ∂μ - (2 * m) * ∫ ω, Y ω ∂μ)
              + μ.real Set.univ • m ^ 2 := by
          rw [integral_const_mul, integral_const]
        _ = (∫ ω, (truncBasis L (X ω)) ^ 2 ∂μ)
              - 2 * truncMean μ ε L * (∫ ω, truncBasis L (X ω) ∂μ)
              + (truncMean μ ε L) ^ 2 := by
          simp [Y, m, MeasureTheory.probReal_univ]
    have hm2 : Tendsto (fun L : ℕ => 2 * truncMean μ ε L *
        (∫ ω, truncBasis L (X ω) ∂μ)) atTop (𝓝 (0 : ℝ)) := by
      have h := (hm_tend.const_mul (2 : ℝ)).mul hY_integral_tend
      simpa using h
    have hmseq : Tendsto (fun L : ℕ => (truncMean μ ε L) ^ 2) atTop
        (𝓝 (0 : ℝ)) := by
      simpa using hm_tend.pow 2
    have hmain : Tendsto (fun L : ℕ =>
        (∫ ω, (truncBasis L (X ω)) ^ 2 ∂μ)
          - 2 * truncMean μ ε L * (∫ ω, truncBasis L (X ω) ∂μ)
          + (truncMean μ ε L) ^ 2) atTop (𝓝 (σ ^ 2)) := by
      have h := (hYsq_tend.sub hm2).add hmseq
      simpa using h
    simpa [hexpand] using hmain
  have hs_tend : Tendsto (fun L : ℕ => sL μ ε L) atTop (𝓝 σ) := by
    have hsqrt := (Real.continuous_sqrt.tendsto (σ ^ 2)).comp hsLsquared_tend
    simpa [sL, Real.sqrt_sq hσ.le] using hsqrt
  have hev_pos : ∀ᶠ L : ℕ in atTop, 0 < sL μ ε L :=
    hs_tend.eventually (isOpen_Ioi.mem_nhds hσ)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hev_pos
  have ha_tend : Tendsto (fun L : ℕ => σ / sL μ ε L) atTop (𝓝 (1 : ℝ)) := by
    have hconst : Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ) := tendsto_const_nhds
    have h := hconst.div hs_tend hσ.ne'
    simpa [div_self hσ.ne'] using h
  have hYm_sq_int : ∀ L : ℕ,
      Integrable (fun ω => (truncBasis L (X ω) - truncMean μ ε L) ^ 2) μ := by
    intro L
    have hYsqL := hYsq_int L
    have hYLin := hY_int L
    have h2mY : Integrable
        (fun ω => (2 * truncMean μ ε L) * truncBasis L (X ω)) μ :=
      hYLin.const_mul (2 * truncMean μ ε L)
    have hconst : Integrable (fun _ : Ω => (truncMean μ ε L) ^ 2) μ :=
      integrable_const _
    have hsum : Integrable (fun ω =>
        (truncBasis L (X ω)) ^ 2
          - (2 * truncMean μ ε L) * truncBasis L (X ω)
          + (truncMean μ ε L) ^ 2) μ := (hYsqL.sub h2mY).add hconst
    convert hsum using 1
    ext ω
    ring
  have hJ_expand : ∀ L : ℕ,
      (∫ ω, (X ω - epsScaled μ ε σ L (X ω)) ^ 2 ∂μ)
        = (∫ ω, (X ω) ^ 2 ∂μ)
          - 2 * (σ / sL μ ε L) * (∫ ω, X ω * truncBasis L (X ω) ∂μ)
          + (σ / sL μ ε L) ^ 2 * sLsquared μ ε L := by
    intro L
    set a : ℝ := σ / sL μ ε L
    set m : ℝ := truncMean μ ε L
    set Y : Ω → ℝ := fun ω => truncBasis L (X ω)
    have h1 : Integrable (fun ω => (X ω) ^ 2) μ := hX_sq_int
    have h2 : Integrable (fun ω => (2 * a) * (X ω * Y ω)) μ :=
      (hXY_int L).const_mul (2 * a)
    have h3 : Integrable (fun ω => (2 * a * m) * X ω) μ :=
      hX_int.const_mul (2 * a * m)
    have h4 : Integrable (fun ω => a ^ 2 * (Y ω - m) ^ 2) μ :=
      (hYm_sq_int L).const_mul (a ^ 2)
    have hA : Integrable (fun ω => (X ω) ^ 2 - (2 * a) * (X ω * Y ω)) μ :=
      h1.sub h2
    have hB : Integrable
        (fun ω => (2 * a * m) * X ω + a ^ 2 * (Y ω - m) ^ 2) μ :=
      h3.add h4
    have hpoint : (fun ω => (X ω - epsScaled μ ε σ L (X ω)) ^ 2) =
        fun ω => ((X ω) ^ 2 - (2 * a) * (X ω * Y ω))
          + ((2 * a * m) * X ω + a ^ 2 * (Y ω - m) ^ 2) := by
      funext ω
      simp [a, m, Y, epsScaled, epsHat]
      ring
    calc
      (∫ ω, (X ω - epsScaled μ ε σ L (X ω)) ^ 2 ∂μ)
          = ∫ ω, ((X ω) ^ 2 - (2 * a) * (X ω * Y ω))
              + ((2 * a * m) * X ω + a ^ 2 * (Y ω - m) ^ 2) ∂μ := by
            rw [hpoint]
      _ = (∫ ω, ((X ω) ^ 2 - (2 * a) * (X ω * Y ω)) ∂μ)
            + ∫ ω, ((2 * a * m) * X ω + a ^ 2 * (Y ω - m) ^ 2) ∂μ := by
            rw [integral_add hA hB]
      _ = ((∫ ω, (X ω) ^ 2 ∂μ)
              - ∫ ω, (2 * a) * (X ω * Y ω) ∂μ)
            + ((∫ ω, (2 * a * m) * X ω ∂μ)
              + ∫ ω, a ^ 2 * (Y ω - m) ^ 2 ∂μ) := by
            rw [integral_sub h1 h2, integral_add h3 h4]
      _ = ((∫ ω, (X ω) ^ 2 ∂μ)
              - (2 * a) * ∫ ω, X ω * Y ω ∂μ)
            + (((2 * a * m) * ∫ ω, X ω ∂μ)
              + a ^ 2 * ∫ ω, (Y ω - m) ^ 2 ∂μ) := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
      _ = (∫ ω, (X ω) ^ 2 ∂μ)
            - 2 * (σ / sL μ ε L) * (∫ ω, X ω * truncBasis L (X ω) ∂μ)
            + (σ / sL μ ε L) ^ 2 * sLsquared μ ε L := by
            simp [a, m, Y, hXmean, sLsquared, epsHat, X]
  have hJ_tend : Tendsto
      (fun L : ℕ => ∫ ω, (X ω - epsScaled μ ε σ L (X ω)) ^ 2 ∂μ)
      atTop (𝓝 (0 : ℝ)) := by
    have hconst : Tendsto
        (fun _ : ℕ => ∫ ω, (X ω) ^ 2 ∂μ) atTop (𝓝 (σ ^ 2)) := by
      simpa [hXsecond] using
        (tendsto_const_nhds : Tendsto
          (fun _ : ℕ => ∫ ω, (X ω) ^ 2 ∂μ) atTop
          (𝓝 (∫ ω, (X ω) ^ 2 ∂μ)))
    have h2term : Tendsto
        (fun L : ℕ => 2 * (σ / sL μ ε L) *
          (∫ ω, X ω * truncBasis L (X ω) ∂μ)) atTop
        (𝓝 (2 * σ ^ 2)) := by
      have h := (ha_tend.const_mul (2 : ℝ)).mul hXY_tend
      simpa using h
    have h3term : Tendsto
        (fun L : ℕ => (σ / sL μ ε L) ^ 2 * sLsquared μ ε L) atTop
        (𝓝 (σ ^ 2)) := by
      have h := (ha_tend.pow 2).mul hsLsquared_tend
      simpa using h
    have hRhs : Tendsto
        (fun L : ℕ =>
          (∫ ω, (X ω) ^ 2 ∂μ)
            - 2 * (σ / sL μ ε L) * (∫ ω, X ω * truncBasis L (X ω) ∂μ)
            + (σ / sL μ ε L) ^ 2 * sLsquared μ ε L) atTop
        (𝓝 (0 : ℝ)) := by
      have h := (hconst.sub h2term).add h3term
      convert h using 1
      ring
    simpa [hJ_expand] using hRhs
  have htau_sqrt : Tendsto
      (fun L : ℕ => Real.sqrt
        (∫ ω, (X ω - epsScaled μ ε σ L (X ω)) ^ 2 ∂μ)) atTop
      (𝓝 (0 : ℝ)) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hJ_tend
    simpa using h
  refine ⟨L0, hL0, ?_⟩
  simpa [tauL, X] using htau_sqrt
  /- @proof-region region.target-node.session.317d7cc8ba39c1fc end -/

end Statlib.Imported

