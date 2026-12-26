import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_1144689858_8691cd8d_2d2729f4
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_1979794882_b5bdc3c1_7712a2fe
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_3297964944_fcc5ef77_6c211380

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
theorem sgd_one_step_factor_46df6514 : ∀ {d : ℕ} (hd : 0 < d)
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (g : SGDState d → ℝ → ℝ) (a : SGDState d)
    (p mu L : ℝ) (hp : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hDiff : ∀ v : ℝ, ContDiff ℝ 1 (fun z : SGDState d => g z v))
    (hGradMeas : Measurable (fun zv : SGDState d × ℝ => sgdGradient g zv.1 zv.2))
    (hGradAtRef : MemLp (sgdGradient g a) (ENNReal.ofReal p) Pi)
    (hGradLip : ∀ z z' : SGDState d,
      MemLp (fun v : ℝ => sgdGradient g z v - sgdGradient g z' v) (ENNReal.ofReal p) Pi ∧
      sgdMomentNorm p Pi (fun v : ℝ => sgdGradient g z v - sgdGradient g z' v) ≤
        L * ‖z - z'‖)
    (hStrong : ∀ z z' : SGDState d,
      mu * ‖z - z'‖ ^ (2 : ℕ) ≤
        Inner.inner ℝ (sgdMeanGradient g Pi z - sgdMeanGradient g Pi z') (z - z'))
    (gamma : ℝ) (hgamma : 0 < gamma) (hStep : gamma < sgdStepBoundary p mu L),
    ∃ rho : ℝ, 0 ≤ rho ∧ rho < 1 ∧ rho ^ p = sgdRhoPower p mu L gamma ∧
      ∀ z z' : SGDState d,
        MemLp (fun v : ℝ => sgdUpdate g gamma (z, v) - sgdUpdate g gamma (z', v))
          (ENNReal.ofReal p) Pi ∧
        (∫ v : ℝ, ‖sgdUpdate g gamma (z, v) - sgdUpdate g gamma (z', v)‖ ^ p ∂Pi) ≤
          rho ^ p * ‖z - z'‖ ^ p := by
  /- @proof-region region.target-node.session.7509d99247206c8e begin -/
  intro d hd Pi inst g a p mu L hp hmu hL hDiff hGradMeas hGradAtRef hGradLip hStrong
    gamma hgamma hStep
  have hp0 : 0 < p := by linarith
  have hpOne : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hLpInt (f : ℝ → SGDState d) (hf : MemLp f (ENNReal.ofReal p) Pi) :
      Integrable f Pi := hf.integrable hpOne
  have hMomentInt (f : ℝ → SGDState d) (hf : MemLp f (ENNReal.ofReal p) Pi) :
      Integrable (fun v => ‖f v‖ ^ p) Pi := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow'
  have hGradInt (z : SGDState d) : Integrable (sgdGradient g z) Pi := by
    have h := ((hGradLip z a).1).add hGradAtRef
    apply hLpInt
    change MemLp (fun v => sgdGradient g z v - sgdGradient g a v + sgdGradient g a v)
      (ENNReal.ofReal p) Pi at h
    simpa only [sub_add_cancel] using h
  have hEstimate (z z' : SGDState d) :
      MemLp (fun v : ℝ => sgdUpdate g gamma (z, v) - sgdUpdate g gamma (z', v))
        (ENNReal.ofReal p) Pi ∧
      (∫ v : ℝ, ‖sgdUpdate g gamma (z, v) - sgdUpdate g gamma (z', v)‖ ^ p ∂Pi) ≤
        sgdRhoPower p mu L gamma * ‖z - z'‖ ^ p := by
    let x := z - z'
    let D : ℝ → SGDState d := fun v => sgdGradient g z v - sgdGradient g z' v
    let Y : ℝ → SGDState d := fun v => (-gamma) • D v
    have hD : MemLp D (ENNReal.ofReal p) Pi := (hGradLip z z').1
    have hY : MemLp Y (ENNReal.ofReal p) Pi := hD.const_smul (-gamma)
    have hX : MemLp (fun v => x + Y v) (ENNReal.ofReal p) Pi :=
      (memLp_const x).add hY
    have hEq (v : ℝ) :
        sgdUpdate g gamma (z, v) - sgdUpdate g gamma (z', v) = x + Y v := by
      dsimp [sgdUpdate, x, Y, D]
      rw [neg_smul, smul_sub]
      abel
    simp only [hEq]
    refine ⟨hX, ?_⟩
    change (∫ v, ‖x + Y v‖ ^ p ∂Pi) ≤ sgdRhoPower p mu L gamma * ‖x‖ ^ p
    by_cases hx : x = 0
    · have he : z = z' := sub_eq_zero.mp hx
      have hy0 (v : ℝ) : Y v = 0 := by simp [Y, D, he]
      simp [hx, hy0, Real.zero_rpow hp0.ne']
    let delta := ‖x‖
    have hdelta : 0 < delta := norm_pos_iff.mpr hx
    have hiY := hLpInt Y hY
    have hiI : Integrable (fun v => Inner.inner ℝ x (Y v)) Pi := hiY.const_inner x
    have hiX := hMomentInt _ hX
    have hiM := hMomentInt Y hY
    have hI : (∫ v, Inner.inner ℝ x (Y v) ∂Pi) ≤ -gamma * (mu * delta ^ (2 : ℕ)) := by
      rw [integral_inner (𝕜 := ℝ) hiY x]
      change Inner.inner ℝ x (∫ v, (-gamma) • D v ∂Pi) ≤ _
      rw [integral_smul, real_inner_smul_right]
      change -gamma * Inner.inner ℝ x (∫ v, sgdGradient g z v - sgdGradient g z' v ∂Pi) ≤ _
      rw [integral_sub (hGradInt z) (hGradInt z'), real_inner_comm]
      exact mul_le_mul_of_nonpos_left (hStrong z z') (by linarith)
    have hYnorm (v : ℝ) : ‖Y v‖ = gamma * ‖D v‖ := by
      simp [Y, norm_smul, abs_of_pos hgamma]
    have hMomentY : (∫ v, ‖Y v‖ ^ p ∂Pi) ≤ (gamma * L * delta) ^ p := by
      have hNonneg : 0 ≤ ∫ v, ‖D v‖ ^ p ∂Pi :=
        integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg (D v)) p
      have hLe : (∫ v, ‖D v‖ ^ p ∂Pi) ^ (1 / p) ≤ L * delta := (hGradLip z z').2
      have hPow := Real.rpow_le_rpow (Real.rpow_nonneg hNonneg (1 / p)) hLe hp0.le
      have hexp : 1 / p * p = 1 := by field_simp
      rw [← Real.rpow_mul hNonneg, hexp, Real.rpow_one] at hPow
      have hv (v : ℝ) : ‖Y v‖ ^ p = gamma ^ p * ‖D v‖ ^ p := by
        rw [hYnorm, Real.mul_rpow hgamma.le (norm_nonneg (D v))]
      simp only [hv]
      rw [integral_const_mul, mul_assoc gamma L delta,
        Real.mul_rpow hgamma.le (mul_nonneg hL.le hdelta.le)]
      exact mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hgamma.le p)
    have hNormY : (∫ v, ‖Y v‖ ^ p ∂Pi) ^ (1 / p) ≤ gamma * L * delta := by
      have hNonneg : 0 ≤ ∫ v, ‖Y v‖ ^ p ∂Pi :=
        integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg (Y v)) p
      have hB : 0 ≤ gamma * L * delta := mul_nonneg (mul_nonneg hgamma.le hL.le) hdelta.le
      have h := Real.rpow_le_rpow hNonneg hMomentY (div_nonneg zero_le_one hp0.le)
      have hexp : p * (1 / p) = 1 := by field_simp
      rw [← Real.rpow_mul hB, hexp, Real.rpow_one] at h
      exact h
    have hDeltaPow : delta ^ (p - 2) * delta ^ (2 : ℕ) = delta ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hdelta]
      congr 1
      push_cast
      ring
    have hLinear : p * delta ^ (p - 2) * (∫ v, Inner.inner ℝ x (Y v) ∂Pi) ≤
        -(p * mu * gamma) * delta ^ p := by
      calc
        _ ≤ p * delta ^ (p - 2) * (-gamma * (mu * delta ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hI (mul_nonneg hp0.le (Real.rpow_nonneg hdelta.le _))
        _ = -(p * mu * gamma) * delta ^ p := by rw [← hDeltaPow]; ring
    let c := p * delta ^ (p - 2)
    have hiLin : Integrable (fun v => c * Inner.inner ℝ x (Y v)) Pi := hiI.const_mul c
    have hiBase : Integrable (fun _ : ℝ => delta ^ p) Pi := integrable_const _
    have hIntBase : (∫ _ : ℝ, delta ^ p ∂Pi) = delta ^ p := by simp
    have hIntegrate (S : ℝ → ℝ) (hiS : Integrable S Pi)
        (hpoint : ∀ v, ‖x + Y v‖ ^ p ≤ delta ^ p + c * Inner.inner ℝ x (Y v) + S v) :
        (∫ v, ‖x + Y v‖ ^ p ∂Pi) ≤ delta ^ p + (-(p * mu * gamma) * delta ^ p) +
          ∫ v, S v ∂Pi := by
      calc
        _ ≤ ∫ v, (delta ^ p + c * Inner.inner ℝ x (Y v) + S v) ∂Pi :=
          integral_mono hiX ((hiBase.add hiLin).add hiS) hpoint
        _ = delta ^ p + c * (∫ v, Inner.inner ℝ x (Y v) ∂Pi) + ∫ v, S v ∂Pi := by
          have hiBL : Integrable (fun v => delta ^ p + c * Inner.inner ℝ x (Y v)) Pi :=
            hiBase.add hiLin
          rw [integral_add hiBL hiS, integral_add hiBase hiLin, hIntBase, integral_const_mul]
        _ ≤ _ := add_le_add_left (add_le_add_right hLinear _) _
    have hB : 0 ≤ gamma * L * delta := mul_nonneg (mul_nonneg hgamma.le hL.le) hdelta.le
    by_cases hlt : p < 2
    · let k := (2 : ℝ) ^ (2 - p)
      have hk : 0 ≤ k := Real.rpow_nonneg (by norm_num) _
      have h := hIntegrate (fun v => k * ‖Y v‖ ^ p) (hiM.const_mul k)
        (fun v => angular_remainder_lt_two_8691cd8d p hp hlt x (Y v))
      rw [integral_const_mul] at h
      have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hMomentY hk) _)
      refine h'.trans_eq ?_
      rw [sgdRhoPower, if_pos hlt, Real.mul_rpow (mul_nonneg hgamma.le hL.le) hdelta.le,
        Real.mul_rpow hgamma.le hL.le]
      change delta ^ p + -(p * mu * gamma) * delta ^ p +
        (2 : ℝ) ^ (2 - p) * (gamma ^ p * L ^ p * delta ^ p) = _
      ring
    · have hge : 2 ≤ p := le_of_not_gt hlt
      let R : ℝ → ℝ := fun v => ‖Y v‖
      have hR : Measurable R := by
        have hm (w : SGDState d) : Measurable (sgdGradient g w) :=
          hGradMeas.comp (measurable_const.prodMk measurable_id)
        exact (((hm z).sub (hm z')).const_smul (-gamma)).norm
      have hRLp : MemLp (fun v => delta + R v) (ENNReal.ofReal p) Pi :=
        (memLp_const delta).add hY.norm
      have hRpow : Integrable (fun v => (delta + R v) ^ p) Pi := by
        have hv (v : ℝ) : ‖delta + R v‖ = delta + R v :=
          abs_of_nonneg (add_nonneg hdelta.le (norm_nonneg (Y v)))
        simpa only [ENNReal.toReal_ofReal hp0.le, hv] using hRLp.integrable_norm_rpow'
      let S : ℝ → ℝ := fun v => (delta + R v) ^ p - delta ^ p - p * delta ^ (p - 1) * R v
      have hiS : Integrable S Pi :=
        (hRpow.sub hiBase).sub ((hiY.norm).const_mul (p * delta ^ (p - 1)))
      have h := hIntegrate S hiS (fun v => by
        have hv := (le_abs_self _).trans (angular_remainder_ge_two_b5bdc3c1 p hge x (Y v))
        change ‖x + Y v‖ ^ p - delta ^ p - c * Inner.inner ℝ x (Y v) ≤ S v at hv
        linarith only [hv])
      have hRem := averaged_scalar_remainder_fcc5ef77 Pi p delta hge hdelta R hR
        (Filter.Eventually.of_forall fun v => norm_nonneg (Y v)) hiM _ hNormY
      refine h.trans ((add_le_add_right hRem _).trans_eq ?_)
      rw [sgdRhoPower, if_neg hlt]
      have hsum : delta + gamma * L * delta = (1 + gamma * L) * delta := by ring
      have hfac : delta ^ (p - 1) * delta = delta ^ p := by
        rw [← Real.rpow_add_one hdelta.ne']
        congr 1
        ring
      rw [hsum, Real.mul_rpow (by linarith [mul_pos hgamma hL]) hdelta.le]
      rw [show p * delta ^ (p - 1) * (gamma * L * delta) =
        p * gamma * L * (delta ^ (p - 1) * delta) by ring, hfac]
      change delta ^ p + -(p * mu * gamma) * delta ^ p +
        ((1 + gamma * L) ^ p * delta ^ p - delta ^ p - p * gamma * L * delta ^ p) = _
      ring
  have hLt : sgdRhoPower p mu L gamma < 1 := by
    by_cases hlt : p < 2
    · let K := (2 : ℝ) ^ (2 - p) * L ^ p
      have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hL _)
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hRatio : 0 ≤ p * mu / K := (div_pos (mul_pos hp0 hmu) hK).le
      rw [sgdStepBoundary, if_pos hlt] at hStep
      change gamma < (p * mu / K) ^ (1 / (p - 1)) at hStep
      have hs := Real.rpow_lt_rpow hgamma.le hStep hp1
      have he : 1 / (p - 1) * (p - 1) = 1 := by field_simp
      rw [← Real.rpow_mul hRatio, he, Real.rpow_one] at hs
      have hs' : gamma ^ (p - 1) * K < p * mu := (lt_div_iff₀ hK).mp hs
      have ht := mul_lt_mul_of_pos_right hs' hgamma
      have he' : gamma ^ (p - 1) * gamma = gamma ^ p := by
        rw [← Real.rpow_add_one hgamma.ne', sub_add_cancel]
      rw [show gamma ^ (p - 1) * K * gamma = gamma ^ (p - 1) * gamma * K by ring,
        he'] at ht
      rw [sgdRhoPower, if_pos hlt]
      change 1 - p * mu * gamma + gamma ^ p * (2 : ℝ) ^ (2 - p) * L ^ p < 1
      rw [mul_assoc (gamma ^ p) ((2 : ℝ) ^ (2 - p)) (L ^ p)]
      change 1 - p * mu * gamma + gamma ^ p * K < 1
      linarith only [ht]
    · rw [sgdRhoPower, if_neg hlt]
      rw [sgdStepBoundary, if_neg hlt] at hStep
      let f : ℝ → ℝ := fun t => (1 + t * L) ^ p - (1 + p * t * L + p * mu * t)
      have hf0 : f 0 = 0 := by simp [f]
      have h_id : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id _
      have h_lin (b : ℝ) : HasDerivAt (fun t : ℝ => t * b) b 0 := by
        simpa only [one_mul, mul_zero, add_zero] using h_id.fun_mul (hasDerivAt_const 0 b)
      have h_base : HasDerivAt (fun t : ℝ => 1 + t * L) L 0 := by
        simpa only [zero_add] using (hasDerivAt_const 0 (1 : ℝ)).fun_add (h_lin L)
      have h_pow : HasDerivAt (fun t : ℝ => (1 + t * L) ^ p) (L * p) 0 := by
        simpa only [zero_mul, add_zero, Real.one_rpow, mul_one] using
          h_base.rpow_const (p := p) (Or.inr hp.le)
      have h_aff : HasDerivAt (fun t : ℝ => 1 + p * t * L + p * mu * t)
          (p * L + p * mu) 0 := by
        have heq : (fun t : ℝ => 1 + p * t * L + p * mu * t) =
            (fun t : ℝ => 1 + t * (p * L) + t * (p * mu)) := by
          funext t
          ring
        rw [heq]
        simpa only [zero_add] using
          ((hasDerivAt_const 0 (1 : ℝ)).fun_add (h_lin (p * L))).fun_add (h_lin (p * mu))
      have hf : HasDerivAt f (-(p * mu)) 0 := by
        convert h_pow.fun_sub h_aff using 1 <;> ring
      have hn : -(p * mu) < 0 := neg_neg_of_pos (mul_pos hp0 hmu)
      have hEventually := hf.tendsto_slope_zero_right.eventually_lt tendsto_const_nhds hn
      have hEventuallyPos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
      have hEventuallySmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < gamma :=
        nhdsWithin_le_nhds (continuousAt_id.eventually_lt
          (show ContinuousAt (fun _ : ℝ => gamma) 0 from continuous_const.continuousAt) hgamma)
      obtain ⟨t, hslope, ht, htγ⟩ := (hEventually.and (hEventuallyPos.and hEventuallySmall)).exists
      have hft : f t < 0 := by
        change t⁻¹ * (f (0 + t) - f 0) < 0 at hslope
        rw [zero_add, hf0, sub_zero] at hslope
        exact lt_of_not_ge fun hn' => (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hn')) hslope
      by_contra! hContra
      have hfg : 0 ≤ f gamma := by
        dsimp [f]
        linarith only [hContra]
      have hcont : Continuous f := by
        have hbase : Continuous (fun t : ℝ => 1 + t * L) := by fun_prop
        have hpow := (Real.continuous_rpow_const hp0.le).comp hbase
        exact hpow.sub (by fun_prop)
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc htγ.le hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f t) (f gamma) from ⟨hft.le, hfg⟩)
      have hrPos : 0 < r := ht.trans_le hr.1
      have hroot : (1 + r * L) ^ p = 1 + p * r * L + p * mu * r := sub_eq_zero.mp hfr
      have hInfLe : sInf {s : ℝ | 0 < s ∧ (1 + s * L) ^ p = 1 + p * s * L + p * mu * s} ≤ r :=
        csInf_le ⟨0, fun _ hs => hs.1.le⟩ ⟨hrPos, hroot⟩
      exact (not_lt_of_ge (hInfLe.trans hr.2)) hStep
  have hNonneg : 0 ≤ sgdRhoPower p mu L gamma := by
    let i : Fin d := ⟨0, hd⟩
    let u : SGDState d := EuclideanSpace.single i (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.norm_single]
    have h := (hEstimate u 0).2
    rw [sub_zero, hu, Real.one_rpow, mul_one] at h
    exact (integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) p).trans h
  let rho := sgdRhoPower p mu L gamma ^ (1 / p)
  have hR : rho ^ p = sgdRhoPower p mu L gamma := by
    have he : 1 / p * p = 1 := by field_simp
    dsimp only [rho]
    rw [← Real.rpow_mul hNonneg, he, Real.rpow_one]
  have hInv : 0 < 1 / p := div_pos zero_lt_one hp0
  refine ⟨rho, Real.rpow_nonneg hNonneg _, ?_, hR, ?_⟩
  · simpa only [Real.one_rpow] using Real.rpow_lt_rpow hNonneg hLt hInv
  · simpa only [hR] using hEstimate
  /- @proof-region region.target-node.session.7509d99247206c8e end -/

end Statlib.Imported

