import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem gaussian_tail_calculus_2b7e6cf7 : let gamma : Measure ℝ := gaussianReal 0 1
    gamma = (volume : Measure ℝ).withDensity (fun w : ℝ => ENNReal.ofReal (lassoPhiDensity w)) ∧
    Measure.map (fun w : ℝ => -w) gamma = gamma ∧
    NoAtoms gamma ∧
    (∀ a b : ℝ, a < b → 0 < gamma (Set.Ioo a b)) ∧
    Integrable (fun _ : ℝ => (1 : ℝ)) gamma ∧
    Integrable (fun w : ℝ => w) gamma ∧
    Integrable (fun w : ℝ => w ^ 2) gamma ∧
    (∫ w : ℝ, w ∂gamma) = 0 ∧
    (∫ w : ℝ, w ^ 2 ∂gamma) = 1 ∧
    (∀ z : ℝ,
      HasDerivAt lassoPhi (lassoPhiDensity z) z ∧
      1 - lassoPhi z = lassoPhi (-z) ∧
      (∫ w in Set.Ioi z, lassoPhiDensity w ∂volume) = lassoPhi (-z) ∧
      (∫ w in Set.Ioi z, w * lassoPhiDensity w ∂volume) = lassoPhiDensity z ∧
      (∫ w in Set.Ioi z, w ^ 2 * lassoPhiDensity w ∂volume) =
        z * lassoPhiDensity z + lassoPhi (-z)) ∧
    (∀ a b : ℝ, a ≤ b →
      lassoPhi b - lassoPhi a = ∫ w in a..b, lassoPhiDensity w ∂volume) := by
  /- @proof-region region.target-node.session.63af343b1d7dc7af begin -/
  let γ : Measure ℝ := gaussianReal 0 1
  change γ = _ ∧ _
  have hd : γ = (volume : Measure ℝ).withDensity
      (fun w => ENNReal.ofReal (lassoPhiDensity w)) := by
    simpa only [γ, lassoPhiDensity, gaussianPDF_def] using
      (gaussianReal_of_var_ne_zero 0 (v := 1) one_ne_zero)
  have hn : Measure.map (fun w => -w) γ = γ := by
    simpa only [γ, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have ha : NoAtoms γ := noAtoms_gaussianReal one_ne_zero
  letI : NoAtoms γ := ha
  have hpos (x : ℝ) : 0 < lassoPhiDensity x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hder (x : ℝ) : HasDerivAt lassoPhiDensity (-x * lassoPhiDensity x) x :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x
  have hc : Continuous lassoPhiDensity := continuous_iff_continuousAt.mpr
    (fun x => (hder x).continuousAt)
  have hpm (a b : ℝ) (hab : a < b) : 0 < γ (Set.Ioo a b) := by
    rw [hd, withDensity_apply _ measurableSet_Ioo]
    apply (lintegral_pos_iff_support hc.measurable.ennreal_ofReal).2
    have hs : Function.support (fun w => ENNReal.ofReal (lassoPhiDensity w)) = Set.univ := by
      ext x
      simpa [Function.mem_support] using hpos x
    rw [hs, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp [Real.volume_Ioo, sub_pos.mpr hab]
  have hi0 : Integrable (fun _ : ℝ => (1 : ℝ)) γ := integrable_const 1
  have hi1 : Integrable (fun w : ℝ => w) γ := by
    simpa only [pow_one] using
      (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
        (μ₀ := 0) (v := 1) 1 1 (by simp)).integrable le_rfl
  have hi2 : Integrable (fun w : ℝ => w ^ 2) γ :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
      (μ₀ := 0) (v := 1) 2 1 (by simp)).integrable le_rfl
  have hm1 : (∫ w : ℝ, w ∂γ) = 0 := integral_id_gaussianReal
  have hm2 : (∫ w : ℝ, w ^ 2 ∂γ) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa only [γ, id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  have hmass (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ w in s, lassoPhiDensity w ∂volume) = γ.real s := by
    have ht : (fun w => (ENNReal.ofReal (lassoPhiDensity w)).toReal) = lassoPhiDensity := by
      funext w
      exact ENNReal.toReal_ofReal (le_of_lt (hpos w))
    rw [← ht, integral_toReal hc.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    change _ = (γ s).toReal
    rw [hd, withDensity_apply _ hs]
  have hleft (x : ℝ) : lassoPhi x = γ.real (Set.Iic x) := cdf_eq_real _ _
  have hreflect (z : ℝ) : γ (Set.Ioi z) = γ (Set.Iio (-z)) := by
    rw [← hn, Measure.map_apply measurable_neg measurableSet_Ioi, hn]
    congr 1
    ext w
    change z < -w ↔ w < -z
    constructor <;> intro h <;> linarith
  have htail (z : ℝ) : γ.real (Set.Ioi z) = lassoPhi (-z) := by
    rw [hleft]
    change (γ (Set.Ioi z)).toReal = (γ (Set.Iic (-z))).toReal
    rw [hreflect]
    have hs : Set.Iic (-z) \ {-z} = Set.Iio (-z) := by
      ext w
      simp only [Set.mem_diff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_Iio]
      exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨le_of_lt h, ne_of_lt h⟩⟩
    rw [← hs, measure_diff_null (NoAtoms.measure_singleton (μ := γ) _)]
  have hcompl (z : ℝ) : 1 - lassoPhi z = lassoPhi (-z) := by
    have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iic (a := z))
    rw [Set.compl_Iic, ← hleft, htail, probReal_univ] at h
    linarith
  have hint (a b : ℝ) (hab : a ≤ b) :
      lassoPhi b - lassoPhi a = ∫ w in a..b, lassoPhiDensity w ∂volume := by
    rw [hleft, hleft, intervalIntegral.integral_of_le hab, hmass _ measurableSet_Ioc,
      ← Set.Iic_diff_Iic]
    exact (measureReal_diff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic).symm
  have hPhi (z : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity z) z := by
    have he : lassoPhi =ᶠ[nhds z]
        (fun u => lassoPhi (z - 1) + ∫ w in (z - 1)..u, lassoPhiDensity w) := by
      filter_upwards [Ioi_mem_nhds (show z - 1 < z by linarith)] with u hu
      have hh := hint (z - 1) u (le_of_lt hu)
      linarith
    apply he.hasDerivAt_iff.mpr
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (z - 1) z)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have hw (f : ℝ → ℝ) (hf : Integrable f γ) :
      Integrable (fun w => f w * lassoPhiDensity w) volume := by
    rw [hd] at hf
    have hw' := (integrable_withDensity_iff_integrable_smul
      (μ := (volume : Measure ℝ)) hc.measurable.real_toNNReal (g := f)).mp hf
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt (hpos _)),
      smul_eq_mul, mul_comm] using hw'
  have hj0 : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
  have hj1 : Integrable (fun w => w * lassoPhiDensity w) volume := hw _ hi1
  have hj2 : Integrable (fun w => w ^ 2 * lassoPhiDensity w) volume := hw _ hi2
  refine ⟨hd, hn, ha, hpm, hi0, hi1, hi2, hm1, hm2, ?_, hint⟩
  intro z
  have ht0 : (∫ w in Set.Ioi z, lassoPhiDensity w ∂volume) = lassoPhi (-z) :=
    (hmass _ measurableSet_Ioi).trans (htail z)
  refine ⟨hPhi z, hcompl z, ht0, ?_, ?_⟩
  · have hD (x : ℝ) : HasDerivAt (fun w => -lassoPhiDensity w)
        (x * lassoPhiDensity x) x := by
      convert (hder x).neg using 1 <;> ring
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (a := z) (fun x _ => hD x) hj1.integrableOn hj0.neg.integrableOn
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := z)
      (fun x _ => hD x) hj1.integrableOn hlim
  · have hD (x : ℝ) : HasDerivAt (fun w => -(w * lassoPhiDensity w))
        (x ^ 2 * lassoPhiDensity x - lassoPhiDensity x) x := by
      convert ((hasDerivAt_id x).mul (hder x)).neg using 1 <;> simp [id] <;> ring
    have hJ : IntegrableOn (fun w => w ^ 2 * lassoPhiDensity w - lassoPhiDensity w)
        (Set.Ioi z) volume := (hj2.sub hj0).integrableOn
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (a := z) (fun x _ => hD x) hJ hj1.neg.integrableOn
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z)
      (fun x _ => hD x) hJ hlim
    rw [integral_sub hj2.integrableOn hj0.integrableOn, ht0] at hh
    linarith
  /- @proof-region region.target-node.session.63af343b1d7dc7af end -/

end

end Statlib.Imported

