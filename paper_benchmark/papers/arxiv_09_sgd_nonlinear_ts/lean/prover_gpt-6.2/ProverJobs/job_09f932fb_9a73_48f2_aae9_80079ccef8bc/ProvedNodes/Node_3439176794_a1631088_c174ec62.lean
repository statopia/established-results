import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem population_minimum_mean_zero_a1631088 : ∀ {d : ℕ}
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (g : SGDState d → ℝ → ℝ) (a : SGDState d)
    (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hLossMeas : ∀ z : SGDState d, Measurable (g z))
    (hLoss : ∀ z : SGDState d, Integrable (g z) Pi)
    (hMin : ∀ z : SGDState d, sgdObjective g Pi a ≤ sgdObjective g Pi z)
    (hDiff : ∀ v : ℝ, ContDiff ℝ 1 (fun z : SGDState d => g z v))
    (hGradMeas : Measurable (fun q : SGDState d × ℝ => sgdGradient g q.1 q.2))
    (hGradAtMin : MemLp (sgdGradient g a) (ENNReal.ofReal p) Pi)
    (hGradLip : ∀ z z' : SGDState d,
      MemLp (fun v : ℝ => sgdGradient g z v - sgdGradient g z' v) (ENNReal.ofReal p) Pi ∧
      sgdMomentNorm p Pi (fun v : ℝ => sgdGradient g z v - sgdGradient g z' v) ≤
        L * ‖z - z'‖),
    sgdMeanGradient g Pi a = 0 := by
  /- @proof-region region.target-node.session.ee29afb7eb82b7e3 begin -/
  intro d Pi inst g a p L hp hL hLossMeas hLoss hMin hDiff hGradMeas hGradAtMin hGradLip
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have haInt : Integrable (sgdGradient g a) Pi := hGradAtMin.integrable hp1
  have hdiffInt (z : SGDState d) :
      Integrable (fun v => sgdGradient g z v - sgdGradient g a v) Pi :=
    (hGradLip z a).1.integrable hp1
  have hdiffBound (z : SGDState d) :
      (∫ v, ‖sgdGradient g z v - sgdGradient g a v‖ ∂Pi) ≤ L * ‖z - a‖ := by
    let f : ℝ → SGDState d := fun v => sgdGradient g z v - sgdGradient g a v
    have hf : MemLp f (ENNReal.ofReal p) Pi := (hGradLip z a).1
    have hnorm := eLpNorm_le_eLpNorm_of_exponent_le hp1 hf.1
    have heq : eLpNorm f (ENNReal.ofReal p) Pi = ENNReal.ofReal (sgdMomentNorm p Pi f) := by
      rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp)]
      simp [sgdMomentNorm, ENNReal.toReal_ofReal hp0.le, one_div]
    rw [heq, eLpNorm_one_eq_lintegral_enorm] at hnorm
    change (∫ v, ‖f v‖ ∂Pi) ≤ _
    rw [integral_norm_eq_lintegral_enorm hf.1]
    refine le_trans (ENNReal.toReal_mono (by simp) hnorm) ?_
    rw [ENNReal.toReal_ofReal (by unfold sgdMomentNorm; positivity)]
    exact (hGradLip z a).2
  have hStep (u : SGDState d) :
      |sgdObjective g Pi (a + u) - sgdObjective g Pi a -
        inner ℝ u (sgdMeanGradient g Pi a)| ≤ L * ‖u‖ ^ 2 := by
    let path : ℝ → SGDState d := fun t => a + t • u
    let ell : SGDState d →L[ℝ] ℝ := innerSL ℝ u
    let K : ℝ × ℝ → ℝ := fun q =>
      ell (sgdGradient g (path q.1) q.2 - sgdGradient g a q.2)
    have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
    have hKmeas : Measurable K := by
      apply ell.continuous.measurable.comp
      exact (hGradMeas.comp ((hpath.measurable.comp measurable_fst).prodMk measurable_snd)).sub
        (hGradMeas.comp (measurable_const.prodMk measurable_snd))
    have hKslice (t : ℝ) : Integrable (fun v => K (t, v)) Pi :=
      ell.integrable_comp (hdiffInt (path t))
    have hKbound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
        (∫ v, ‖K (t, v)‖ ∂Pi) ≤ L * ‖u‖ ^ 2 := by
      have hdist : ‖path t - a‖ ≤ ‖u‖ := by
        change ‖a + t • u - a‖ ≤ ‖u‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      calc
        (∫ v, ‖K (t, v)‖ ∂Pi) ≤
            ∫ v, ‖u‖ * ‖sgdGradient g (path t) v - sgdGradient g a v‖ ∂Pi := by
          refine integral_mono (hKslice t).norm ((hdiffInt (path t)).norm.const_mul _) ?_
          intro v
          change |ell (sgdGradient g (path t) v - sgdGradient g a v)| ≤ _
          exact abs_real_inner_le_norm u (sgdGradient g (path t) v - sgdGradient g a v)
        _ = ‖u‖ * (∫ v, ‖sgdGradient g (path t) v - sgdGradient g a v‖ ∂Pi) := by
          rw [integral_const_mul]
        _ ≤ ‖u‖ * (L * ‖path t - a‖) :=
          mul_le_mul_of_nonneg_left (hdiffBound _) (norm_nonneg _)
        _ ≤ L * ‖u‖ ^ 2 := by
          calc
            _ ≤ ‖u‖ * (L * ‖u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hL.le) (norm_nonneg _)
            _ = _ := by ring
    have hFTC (v : ℝ) : (∫ t in (0 : ℝ)..1, K (t, v)) =
        g (a + u) v - g a v - ell (sgdGradient g a v) := by
      let D : ℝ → ℝ := fun t => (fderiv ℝ (fun z => g z v) (path t)) u
      have hD : Continuous D :=
        (((hDiff v).continuous_fderiv (by norm_num)).comp hpath).clm_apply continuous_const
      have hDeriv (t : ℝ) : HasDerivAt (fun s => g (path s) v) (D t) t := by
        have ht : HasDerivAt path u t := by
          simpa [path] using (((hasDerivAt_id t).smul_const u).const_add a)
        exact (((hDiff v).differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t ht
      have hD_eq (t : ℝ) : D t = ell (sgdGradient g (path t) v) := by
        have hd := ((hDiff v).differentiable (by norm_num)).differentiableAt (x := path t)
        have he := hd.hasGradientAt.hasFDerivAt.unique hd.hasFDerivAt
        change fderiv ℝ (fun z => g z v) (path t) u = _
        rw [← he, InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rfl
      have hFTC' := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hDeriv t) (hD.intervalIntegrable 0 1)
      have hK_eq : (fun t => K (t, v)) = fun t => D t - ell (sgdGradient g a v) := by
        funext t
        simp only [K, map_sub, hD_eq]
      rw [hK_eq, intervalIntegral.integral_sub (hD.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1), hFTC', intervalIntegral.integral_const]
      simp [path]
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    have hμ : μ Set.univ = 1 := by
      simp [μ, Real.volume_Ioc]
    letI : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
    have hKb : (fun t => ∫ v, ‖K (t, v)‖ ∂Pi) ≤ᶠ[ae μ] fun _ => L * ‖u‖ ^ 2 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Set.Ioc 0 1) measurableSet_Ioc] with t ht
      exact hKbound t ht
    have hKbMeas : StronglyMeasurable (fun t => ∫ v, ‖K (t, v)‖ ∂Pi) :=
      StronglyMeasurable.integral_prod_right (f := fun t v => ‖K (t, v)‖)
        hKmeas.norm.stronglyMeasurable
    have hConst : Integrable (fun _ : ℝ => L * ‖u‖ ^ 2) μ := integrable_const _
    have hKbInt : Integrable (fun t => ∫ v, ‖K (t, v)‖ ∂Pi) μ := by
      refine hConst.mono' hKbMeas.aestronglyMeasurable ?_
      filter_upwards [hKb] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact ht
    have hKInt : Integrable K (μ.prod Pi) :=
      (integrable_prod_iff hKmeas.aestronglyMeasurable).2
        ⟨Eventually.of_forall hKslice, hKbInt⟩
    have hswap : (∫ v, ∫ t, K (t, v) ∂μ ∂Pi) = ∫ t, ∫ v, K (t, v) ∂Pi ∂μ :=
      (integral_prod_symm K hKInt).symm.trans (integral_prod K hKInt)
    have hRepr : sgdObjective g Pi (a + u) - sgdObjective g Pi a -
        inner ℝ u (sgdMeanGradient g Pi a) = ∫ v, ∫ t, K (t, v) ∂μ ∂Pi := by
      have hv (v : ℝ) : (∫ t, K (t, v) ∂μ) =
          g (a + u) v - g a v - ell (sgdGradient g a v) := by
        simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), μ] using hFTC v
      have hSplit : (∫ v, g (a + u) v - g a v - ell (sgdGradient g a v) ∂Pi) =
          (∫ v, g (a + u) v ∂Pi) - (∫ v, g a v ∂Pi) - ell (∫ v, sgdGradient g a v ∂Pi) := by
        calc
          _ = (∫ v, g (a + u) v - g a v ∂Pi) - (∫ v, ell (sgdGradient g a v) ∂Pi) :=
            integral_sub ((hLoss (a + u)).sub (hLoss a)) (ell.integrable_comp haInt)
          _ = _ := by
            rw [show (∫ v, g (a + u) v - g a v ∂Pi) =
              (∫ v, g (a + u) v ∂Pi) - (∫ v, g a v ∂Pi) from integral_sub (hLoss (a + u)) (hLoss a),
              ell.integral_comp_comm haInt]
      simpa only [hv] using hSplit.symm
    rw [hRepr, hswap, ← Real.norm_eq_abs]
    calc
      ‖∫ t, ∫ v, K (t, v) ∂Pi ∂μ‖ ≤ ∫ t, ‖∫ v, K (t, v) ∂Pi‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, ∫ v, ‖K (t, v)‖ ∂Pi ∂μ :=
        integral_mono (hKInt.integral_prod_left.norm) hKbInt (fun t => norm_integral_le_integral_norm _)
      _ ≤ ∫ _t, L * ‖u‖ ^ 2 ∂μ := integral_mono_ae hKbInt hConst hKb
      _ = L * ‖u‖ ^ 2 := by simp [integral_const, Measure.real, hμ]
  let m := sgdMeanGradient g Pi a
  by_contra hm
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  let c : ℝ := 1 / (2 * L)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcL : L * c = 1 / 2 := by
    dsimp [c]
    field_simp
  let u : SGDState d := (-c) • m
  have hInner : inner ℝ u m = -c * ‖m‖ ^ 2 := by
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hNorm : ‖u‖ = c * ‖m‖ := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
  have hRight : L * ‖u‖ ^ 2 = (c * ‖m‖ ^ 2) / 2 := by
    rw [hNorm]
    calc
      L * (c * ‖m‖) ^ 2 = (L * c) * (c * ‖m‖ ^ 2) := by ring
      _ = _ := by rw [hcL]; ring
  have hh := hStep u
  change |sgdObjective g Pi (a + u) - sgdObjective g Pi a - inner ℝ u m| ≤ _ at hh
  rw [hInner, hRight] at hh
  have hb := (abs_le.mp hh).2
  have hpos : 0 < c * ‖m‖ ^ 2 := by positivity
  have hmin := hMin (a + u)
  linarith
  /- @proof-region region.target-node.session.ee29afb7eb82b7e3 end -/

end Statlib.Imported

