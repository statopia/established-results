import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_normal_tail_calculus_9f500c0b : let P : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let B : ℝ → ℝ := fun t => 2 * lassoPhiDensity t
    P 0 = 1 ∧
      (∀ t : ℝ, 0 < P t ∧ 0 < B t ∧
        HasDerivAt P (-(B t)) t ∧ HasDerivAt B (-t * B t) t) ∧
      (∀ t : ℝ, 0 < t → t * P t < B t) ∧
      Tendsto B atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun t : ℝ => t * B t) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun t : ℝ => t ^ 2 * P t) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.15b3ea0b4d282c92 begin -/
  let P : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
  let B : ℝ → ℝ := fun t => 2 * lassoPhiDensity t
  change P 0 = 1 ∧ (∀ t : ℝ, 0 < P t ∧ 0 < B t ∧
      HasDerivAt P (-(B t)) t ∧ HasDerivAt B (-t * B t) t) ∧
    (∀ t : ℝ, 0 < t → t * P t < B t) ∧ Tendsto B atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => t * B t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => t ^ 2 * P t) atTop (𝓝 0)
  have hv : (1 : NNReal) ≠ 0 := by norm_num
  have hBpos (t : ℝ) : 0 < B t :=
    mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 t hv)
  have hBi : Integrable B volume := (integrable_gaussianPDFReal 0 1).const_mul 2
  have hBform (t : ℝ) : B t = (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
      Real.exp (-(t ^ 2 / 2)) := by
    have he : -(t ^ 2) / 2 = -(t ^ 2 / 2) := by ring
    simp [B, lassoPhiDensity, gaussianPDFReal, mul_assoc, he]
  have hBeven (t : ℝ) : B (-t) = B t := by
    rw [hBform, hBform]
    congr 2 <;> ring
  have hPleft (t : ℝ) : P t = ∫ x in Set.Iic (-t), B x := by
    change 2 * (cdf (gaussianReal 0 1) (-t) : ℝ) = _
    rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (integral_nonneg (fun x => (gaussianPDFReal_pos 0 1 x hv).le))]
    exact (integral_const_mul 2 _).symm
  have hPright (t : ℝ) : P t = ∫ x in Set.Ioi t, B x := by
    rw [hPleft, ← integral_comp_neg_Ioi t B]
    simp only [hBeven]
  have hPzero : P 0 = 1 := by
    have hfull : ∫ x, B x = 2 := by
      change ∫ x, 2 * gaussianPDFReal 0 1 x = _
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]
    have hadd := integral_add_compl (f := B) (s := Set.Iic (0 : ℝ))
      measurableSet_Iic hBi
    rw [Set.compl_Iic, hfull, ← hPright] at hadd
    have hleft : P 0 = ∫ x in Set.Iic (0 : ℝ), B x := by simpa using hPleft 0
    linarith
  have hBd (t : ℝ) : HasDerivAt B (-t * B t) t := by
    have hd : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
      convert (((hasDerivAt_id t).pow 2).div_const 2).neg using 1 <;>
        simp [id] <;> ring
    rw [hBform t]
    convert hd.exp.const_mul (2 * (Real.sqrt (2 * Real.pi))⁻¹) using 1
    · funext x
      exact hBform x
    · ring
  have hPpos (t : ℝ) : 0 < P t := by
    rw [hPright, setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => (hBpos x).le)) hBi.integrableOn]
    have hs : Function.support B = Set.univ := by
      ext x
      simp [Function.support, (hBpos x).ne']
    rw [hs, Set.univ_inter, Real.volume_Ioi]
    simp
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t => (hBd t).continuousAt
  have hPd (t : ℝ) : HasDerivAt P (-(B t)) t := by
    have hF (x : ℝ) : P x = P 0 + ∫ y in (0 : ℝ)..(-x), B y := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (f := B)
        hBi.integrableOn hBi.integrableOn, hPleft x, hPleft 0, neg_zero]
      ring
    have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := -t)
      hBi.intervalIntegrable hBc.stronglyMeasurable.stronglyMeasurableAtFilter
      hBc.continuousAt
    have hn : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    rw [show P = (fun x => P 0 + ∫ y in (0 : ℝ)..(-x), B y) from funext hF]
    simpa [hBeven] using (hd.comp t hn).const_add (P 0)
  let C : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (t : ℝ) (ht : 2 ≤ t) : B t ≤ C * Real.exp (-t) := by
    rw [hBform]
    change C * Real.exp (-(t ^ 2 / 2)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - 2 by linarith)]
  have hlimB : Tendsto B atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    · exact Filter.Eventually.of_forall fun t => (hBpos t).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      exact hbound t ht
  have hlimtB : Tendsto (fun t : ℝ => t * B t) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => C * (t * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (hBpos t).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      calc
        t * B t ≤ t * (C * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (by linarith)
        _ = C * (t * Real.exp (-t)) := by ring
  have hMills (t : ℝ) (ht : 0 < t) : t * P t < B t := by
    have hd : ∀ x ∈ Set.Ici t, HasDerivAt (fun y => -B y) (x * B x) x := by
      intro x _
      simpa using (hBd x).neg
    have hn : Tendsto (fun y => -B y) atTop (𝓝 0) := by simpa using hlimB.neg
    have hi : IntegrableOn (fun x => x * B x) (Set.Ioi t) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hd
        (fun x hx => mul_nonneg (ht.trans (Set.mem_Ioi.mp hx)).le (hBpos x).le) hn
    have he : (∫ x in Set.Ioi t, x * B x) = B t := by
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hn
    have hj : IntegrableOn (fun x => t * B x) (Set.Ioi t) volume :=
      hBi.integrableOn.const_mul t
    have hdiff : IntegrableOn (fun x => x * B x - t * B x) (Set.Ioi t) volume := hi.sub hj
    have hp : ∀ x ∈ Set.Ioi t, 0 < x * B x - t * B x := by
      intro x hx
      rw [← sub_mul]
      exact mul_pos (sub_pos.mpr (Set.mem_Ioi.mp hx)) (hBpos x)
    have hpos : 0 < ∫ x in Set.Ioi t, (x * B x - t * B x) := by
      have hae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi t))] (fun x => x * B x - t * B x) :=
        (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => (hp x hx).le)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hae hdiff]
      have hs : Function.support (fun x => x * B x - t * B x) ∩ Set.Ioi t = Set.Ioi t :=
        Set.inter_eq_right.mpr (fun x hx => (hp x hx).ne')
      rw [hs, Real.volume_Ioi]
      simp
    rw [integral_sub hi hj, he, integral_const_mul, ← hPright] at hpos
    linarith
  refine ⟨hPzero, fun t => ⟨hPpos t, hBpos t, hPd t, hBd t⟩, hMills, hlimB, hlimtB, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimtB
  · exact Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (hPpos t).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htt : 0 < t := by linarith
    calc
      t ^ 2 * P t = t * (t * P t) := by ring
      _ ≤ t * B t := mul_le_mul_of_nonneg_left (hMills t htt).le htt.le
  /- @proof-region region.target-node.session.15b3ea0b4d282c92 end -/

end

end Statlib.Imported

