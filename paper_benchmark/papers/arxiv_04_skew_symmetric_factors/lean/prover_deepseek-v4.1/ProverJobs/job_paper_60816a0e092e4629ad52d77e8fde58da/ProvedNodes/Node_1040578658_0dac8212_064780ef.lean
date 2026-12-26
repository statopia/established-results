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
theorem truncated_array_properties_0dac8212 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : iIndepFun (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      IdentDistrib (upperTriX ε p) (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (L : ℕ) (hL : 0 < sL μ ε L),
    iIndepFun (fun p : UpperTriIndex => upperTriX (truncatedArray μ ε σ L) p) μ ∧
    (∀ p : UpperTriIndex,
      IdentDistrib (upperTriX (truncatedArray μ ε σ L) p)
        (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩) μ μ) ∧
    (0 ≤ (σ / sL μ ε L) * (2 * (L : ℝ)) ∧
      ∀ (p : UpperTriIndex) (ω : Ω),
        |upperTriX (truncatedArray μ ε σ L) p ω| ≤ (σ / sL μ ε L) * (2 * (L : ℝ))) ∧
    (∀ p : UpperTriIndex,
      ∫ ω, upperTriX (truncatedArray μ ε σ L) p ω ∂μ = 0) ∧
    (∀ p : UpperTriIndex,
      ∫ ω, (upperTriX (truncatedArray μ ε σ L) p ω) ^ 2 ∂μ = σ ^ 2) := by
  /- @proof-region region.target-node.session.872aaab8cc40b3e4 begin -/
  intro Ω _ μ _ σ hσ ε hε_meas hε_indep hε_ident L hL
  let scale : ℝ := σ / sL μ ε L
  let g : ℝ → ℝ := fun x => scale * epsHat μ ε L x
  have htruncBasis_meas : Measurable (truncBasis L) := by
    unfold truncBasis
    exact Measurable.ite
      (measurableSet_le (by measurability) measurable_const)
      measurable_id measurable_const
  have hg_meas : Measurable g := by
    dsimp [g, epsHat]
    exact (htruncBasis_meas.sub measurable_const).const_mul scale
  have hcomp_eq :
      (fun p : UpperTriIndex => upperTriX (truncatedArray μ ε σ L) p) =
        fun p : UpperTriIndex => g ∘ upperTriX ε p := by
    funext p ω
    rfl
  have hind :
      iIndepFun (fun p : UpperTriIndex => upperTriX (truncatedArray μ ε σ L) p) μ := by
    rw [hcomp_eq]
    exact hε_indep.comp (fun _ : UpperTriIndex => g) (fun _ => hg_meas)
  have hdist :
      ∀ p : UpperTriIndex,
        IdentDistrib (upperTriX (truncatedArray μ ε σ L) p)
          (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩) μ μ := by
    intro p
    have hp := (hε_ident p).comp hg_meas
    simpa [upperTriX, truncatedArray, epsScaled, g, Function.comp_def] using hp
  have htruncBasis_bound : ∀ x : ℝ, |truncBasis L x| ≤ (L : ℝ) := by
    intro x
    unfold truncBasis
    split_ifs with hx
    · exact hx
    · simp [Nat.cast_nonneg L]
  have hm_bound : |truncMean μ ε L| ≤ (L : ℝ) := by
    unfold truncMean
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => truncBasis L (ε 0 1 ω)) (C := (L : ℝ)) (by
        filter_upwards with ω
        simpa [Real.norm_eq_abs] using htruncBasis_bound (ε 0 1 ω))
    simpa using h
  have hdiff_bound : ∀ x : ℝ, |epsHat μ ε L x| ≤ 2 * (L : ℝ) := by
    intro x
    dsimp only [epsHat]
    have h1 : |truncBasis L x - truncMean μ ε L| ≤
        |truncBasis L x| + |truncMean μ ε L| := by
      calc
        |truncBasis L x - truncMean μ ε L|
          = |truncBasis L x + (-truncMean μ ε L)| := by rw [sub_eq_add_neg]
        _ ≤ |truncBasis L x| + |-truncMean μ ε L| := abs_add_le _ _
        _ = |truncBasis L x| + |truncMean μ ε L| := by rw [abs_neg]
    have h2 := add_le_add (htruncBasis_bound x) hm_bound
    have h3 : |truncBasis L x| + |truncMean μ ε L| ≤ 2 * (L : ℝ) := by
      calc
        _ ≤ (L : ℝ) + (L : ℝ) := h2
        _ = 2 * (L : ℝ) := by ring
    exact le_trans h1 h3
  have hscale_pos : 0 < scale := by
    dsimp [scale]
    exact div_pos hσ hL
  have htrunc_ref_meas :
      Measurable (fun ω => truncBasis L (ε 0 1 ω)) := by
    simpa [upperTriX] using
      htruncBasis_meas.comp (hε_meas ⟨(0, 1), by norm_num⟩)
  have htrunc_ref_integrable :
      Integrable (fun ω => truncBasis L (ε 0 1 ω)) μ := by
    refine (integrable_const (L : ℝ)).mono' htrunc_ref_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    have hb := htruncBasis_bound (ε 0 1 ω)
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L)] using hb
  have href_mean :
      ∫ ω, upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω ∂μ = 0 := by
    have hpoint :
        (fun ω => upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω)
          = fun ω => scale * (truncBasis L (ε 0 1 ω) - truncMean μ ε L) := by
      funext ω
      simp [upperTriX, truncatedArray, epsScaled, epsHat, scale]
    have hsub :
        ∫ ω, (truncBasis L (ε 0 1 ω) - truncMean μ ε L) ∂μ
          = truncMean μ ε L - truncMean μ ε L := by
      rw [integral_sub htrunc_ref_integrable (integrable_const _)]
      rw [show (∫ ω, truncBasis L (ε 0 1 ω) ∂μ) = truncMean μ ε L from rfl]
      simp
    rw [hpoint, integral_const_mul, hsub]
    ring
  have hmean :
      ∀ p : UpperTriIndex,
        ∫ ω, upperTriX (truncatedArray μ ε σ L) p ω ∂μ = 0 := by
    intro p
    calc
      ∫ ω, upperTriX (truncatedArray μ ε σ L) p ω ∂μ
        = ∫ ω, upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω ∂μ :=
            (hdist p).integral_eq
      _ = 0 := href_mean
  have hsq_meas : Measurable (fun x : ℝ => x ^ 2) := by
    measurability
  have hsLsquared_nonneg : 0 ≤ sLsquared μ ε L := by
    unfold sLsquared
    exact integral_nonneg (fun ω => sq_nonneg _)
  have hsL_sq : (sL μ ε L) ^ 2 = sLsquared μ ε L :=
    Real.sq_sqrt hsLsquared_nonneg
  have hscale_sq : scale ^ 2 * sLsquared μ ε L = σ ^ 2 := by
    dsimp [scale]
    rw [← hsL_sq]
    field_simp [ne_of_gt hL]
  have href_sq :
      ∫ ω, (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω) ^ 2 ∂μ = σ ^ 2 := by
    have hfun :
        (fun ω => (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω) ^ 2)
          = fun ω => scale ^ 2 * (epsHat μ ε L (ε 0 1 ω)) ^ 2 := by
      funext ω
      simp [upperTriX, truncatedArray, epsScaled, scale, mul_pow]
    rw [hfun, integral_const_mul]
    change scale ^ 2 * sLsquared μ ε L = σ ^ 2
    exact hscale_sq
  have hsquare :
      ∀ p : UpperTriIndex,
        ∫ ω, (upperTriX (truncatedArray μ ε σ L) p ω) ^ 2 ∂μ = σ ^ 2 := by
    intro p
    have hcomp_sq := (hdist p).comp hsq_meas
    calc
      ∫ ω, (upperTriX (truncatedArray μ ε σ L) p ω) ^ 2 ∂μ
        = ∫ ω, (upperTriX (truncatedArray μ ε σ L) ⟨(0, 1), by norm_num⟩ ω) ^ 2 ∂μ := by
            simpa [Function.comp_def] using hcomp_sq.integral_eq
      _ = σ ^ 2 := href_sq
  refine ⟨hind, hdist, ?_, hmean, hsquare⟩
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (le_of_lt hscale_pos) (by positivity)
  · intro p ω
    have hval :
        upperTriX (truncatedArray μ ε σ L) p ω =
          scale * epsHat μ ε L (upperTriX ε p ω) := rfl
    rw [hval]
    calc
      |scale * epsHat μ ε L (upperTriX ε p ω)|
        = |scale| * |epsHat μ ε L (upperTriX ε p ω)| := abs_mul _ _
      _ = scale * |epsHat μ ε L (upperTriX ε p ω)| := by rw [abs_of_pos hscale_pos]
      _ ≤ scale * (2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdiff_bound (upperTriX ε p ω)) (le_of_lt hscale_pos)
  /- @proof-region region.target-node.session.872aaab8cc40b3e4 end -/

end Statlib.Imported

