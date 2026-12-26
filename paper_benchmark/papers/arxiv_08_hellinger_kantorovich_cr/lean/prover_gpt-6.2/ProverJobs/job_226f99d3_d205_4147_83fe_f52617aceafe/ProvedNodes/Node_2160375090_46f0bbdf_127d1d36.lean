import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_3835759081_fbfd2a2e_c8a0fcfa
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_4227941651_ed91e409_155667cc
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_f023a24134fb4bc6ac36

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported
open PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_ac2_of_finite_action_solution_46f0bbdf : ∀ {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (HKSpace m))
    (hmodel : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (mu t))
    (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m)
    (hsolution : HKFiniteActionSolution lam mu xi v),
    HKAC2 lam mu := by
  /- @proof-region region.target-node.session.c99724101fa30f2e begin -/
  intro m lam hlam0 hlam1 mu hmodel xi v hsolution
  refine ⟨fun t ht => ⟨(hmodel t ht).1, (hmodel t ht).2.2⟩, ?_⟩
  rcases hsolution with ⟨hjoint, haction, hweak, htangent⟩
  let S : Set ℝ := Set.Icc 0 1
  let E : ℝ → ℝ≥0∞ := fun t => hkPairEnergySq lam (mu t) (xi t) (v t)
  have hEfin : (∫⁻ t in S, E t) < ∞ := haction
  have hS : MeasurableSet S := measurableSet_Icc
  have hprob (r : S) : IsProbabilityMeasure (mu r) := (hmodel r r.property).1
  have hcoe : ∀ B : Set (HKSpace m), MeasurableSet B →
      Measurable (fun r : S => mu r B) := by
    apply hk_measurable_measure_family_of_smooth_tests_fbfd2a2e m (fun r => mu r)
    · intro r
      letI := hprob r
      exact IsProbabilityMeasure.measure_univ
    · intro f hf hfc
      have hc := (hweak.2 f hf hfc).1.continuousOn
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
      exact continuousOn_iff_continuous_restrict.mp hc
  have hEsub : Measurable (fun r : S => E r) := by
    let κ : ProbabilityTheory.Kernel S (HKSpace m) :=
      ⟨fun r => mu r, Measure.measurable_of_measurable_coe _ hcoe⟩
    letI : ProbabilityTheory.IsMarkovKernel κ := ⟨hprob⟩
    have hF : Measurable (fun p : S × HKSpace m => ENNReal.ofReal
        (lam * (xi p.1 p.2) ^ 2 + (1 - lam) * ‖v p.1 p.2‖ ^ 2)) := by
      have hξ := hjoint.fst
      have hv := hjoint.snd
      exact ENNReal.continuous_ofReal.measurable.comp
        (((hξ.pow_const (2 : ℕ)).const_mul lam).add ((hv.norm.pow_const (2 : ℕ)).const_mul (1 - lam)))
    change Measurable (fun r : S => ∫⁻ x, ENNReal.ofReal
      (lam * (xi r x) ^ 2 + (1 - lam) * ‖v r x‖ ^ 2) ∂κ r)
    apply Measurable.lintegral_kernel_prod_right
    exact hF
  have hEmeas : AEMeasurable E (volume.restrict S) := by
    obtain ⟨P, hP, hP_id⟩ := hS.exists_measurable_proj (show S.Nonempty from ⟨0, by simp [S]⟩)
    refine (hEsub.comp hP).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hS] with r hr
    change E (P r) = E r
    exact congrArg (fun x : S => E x) (hP_id ⟨r, hr⟩)
  let g : ℝ → ℝ := fun t => Real.sqrt (E t).toReal
  have hg0 (t : ℝ) : 0 ≤ g t := Real.sqrt_nonneg _
  have hgsq (t : ℝ) : g t ^ 2 = (E t).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hEeq : (fun t => ENNReal.ofReal (g t ^ 2)) =ᵐ[volume.restrict S] E := by
    filter_upwards [ae_lt_top' hEmeas hEfin.ne] with t ht
    rw [hgsq, ENNReal.ofReal_toReal ht.ne]
  have hgmeas : AEMeasurable g (volume.restrict S) :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hEmeas.ennreal_toReal
  have hgLp : MemLp g 2 (volume.restrict S) := by
    refine ⟨hgmeas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have hpow : (fun t => ‖g t‖ₑ ^ (2 : ℝ≥0∞).toReal) =ᵐ[volume.restrict S] E := by
      filter_upwards [hEeq] with t ht
      change ‖g t‖ₑ ^ (2 : ℝ≥0∞).toReal = E t
      rw [Real.enorm_of_nonneg (hg0 t), show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hg0 t)]
      exact ht
    rw [lintegral_congr_ae hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hEfin.ne
  have hgInt : IntegrableOn g S volume := hgLp.integrable (by norm_num)
  have hslice (r : ℝ) (hr : r ∈ S) : Measurable (xi r) ∧ Measurable (v r) := by
    have hprod : Measurable (fun x : HKSpace m => ((⟨r, hr⟩ : S), x)) :=
      measurable_const.prodMk measurable_id
    exact ⟨hjoint.fst.comp hprod, hjoint.snd.comp hprod⟩
  have hscale (ν : Measure (HKSpace m)) (c : ℝ) (a : HKSpace m → ℝ)
      (b : HKSpace m → HKSpace m) (ha : Measurable a) (hb : Measurable b) :
      hkPairEnergySq lam ν (fun x => c * a x) (fun x => c • b x) =
        ENNReal.ofReal (c ^ 2) * hkPairEnergySq lam ν a b := by
    unfold hkPairEnergySq
    rw [← lintegral_const_mul (f := fun x => ENNReal.ofReal
      (lam * (a x) ^ 2 + (1 - lam) * ‖b x‖ ^ 2)) _
      (ENNReal.continuous_ofReal.measurable.comp
        (((ha.pow_const (2 : ℕ)).const_mul lam).add ((hb.norm.pow_const (2 : ℕ)).const_mul (1 - lam))))]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_mul (sq_nonneg c), norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    congr 1
    ring
  refine ⟨g, hgLp, ?_⟩
  intro s t hs hst ht
  simp only
  rcases hst.eq_or_lt with rfl | hst'
  · let ρ : ℝ → Measure (HKSpace m) := fun _ => mu s
    let η : ℝ → HKSpace m → ℝ := fun _ _ => 0
    let w : ℝ → HKSpace m → HKSpace m := fun _ _ => 0
    have hzeroE (u : ℝ) : hkPairEnergySq lam (ρ u) (η u) (w u) = 0 := by
      simp [hkPairEnergySq, η, w]
    have hsol : HKTangentSolution lam ρ η w := by
      constructor
      · refine ⟨fun _ _ => hweak.1 s ⟨hs, ht⟩, ?_⟩
        intro f _ _
        refine ⟨((LipschitzWith.const (α := ℝ) (∫ x, f x ∂mu s)).lipschitzOnWith).absolutelyContinuousOnInterval, ?_⟩
        apply Filter.Eventually.of_forall
        intro u
        simpa [HKTestDerivative, ρ, η, w] using
          (hasDerivAt_const u (∫ x, f x ∂mu s)).hasDerivWithinAt (s := S)
      · apply Filter.Eventually.of_forall
        intro u
        refine ⟨fun _ => measurable_const.aestronglyMeasurable,
          fun _ => measurable_const.aestronglyMeasurable, by simp [hzeroE], ?_⟩
        intro e he
        refine ⟨fun _ => 0, contDiff_const, ?_, ?_⟩
        · simp [HasCompactSupport]
        · have hgrad0 (x : HKSpace m) :
              PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.hkGradient
                (fun _ : HKSpace m => 0) x = 0 := by
            change (EuclideanSpace.equiv (Fin m) ℝ).symm
              (fun k => fderiv ℝ (Function.const (HKSpace m) (0 : ℝ)) x
                (EuclideanSpace.single k 1)) = 0
            rw [fderiv_const]
            exact ContinuousLinearEquiv.map_zero _
          simpa [hkPairEnergySq, hgrad0, η, w] using ENNReal.ofReal_pos.mpr he
    have hzero : hkDistanceSq lam (mu s) (mu s) = 0 := by
      apply le_antisymm _ (zero_le _)
      unfold hkDistanceSq
      exact sInf_le ⟨ρ, η, w, rfl, rfl, hsol, by simpa only [hzeroE] using aemeasurable_const,
        by simp [hkAction, hzeroE]⟩
    simp [hzero]
  let J : Set ℝ := Set.Icc s t
  have hJS : J ⊆ S := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hν : volume.restrict J ≤ volume.restrict S := Measure.restrict_mono hJS le_rfl
  have hgi : IntegrableOn g J volume := Integrable.mono_measure hgInt hν
  have hgd : IntervalIntegrable g volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst'.le).2 hgi
  have hA0 : 0 ≤ ∫ r in s..t, g r := intervalIntegral.integral_nonneg hst'.le (fun r _ => hg0 r)
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      hkDistanceSq lam (mu s) (mu t) ≤ ENNReal.ofReal ((∫ r in s..t, g r + δ) ^ 2) := by
    let L : ℝ := ∫ r in s..t, g r + δ
    obtain ⟨R, hRm, hRlip, hRmono, hR0, hR1, hRim, hRac, hRder, hRcomp⟩ :=
      inverse_integral_time_change_ed91e409 s t δ hst' hδ g (fun r _ => hg0 r) hgi
    have hRmem (u : ℝ) (hu : u ∈ S) : R u ∈ J := by
      change R u ∈ Set.Icc s t
      rw [← hRim]
      exact ⟨u, hu, rfl⟩
    have htransfer {p : ℝ → Prop} (hp : ∀ᵐ r ∂volume.restrict S, p r) :
        ∀ᵐ u ∂volume.restrict S, p (R u) :=
      ae_of_ae_map hRm.aemeasurable ((hp.filter_mono (Measure.AbsolutelyContinuous.ae_le
        (show volume.restrict J ≪ volume.restrict S from Measure.absolutelyContinuous_of_le hν))).filter_mono
        hRac.ae_le)
    have hLform : L = (∫ r in s..t, g r) + δ * (t - s) := by
      dsimp [L]
      rw [intervalIntegral.integral_add hgd intervalIntegrable_const,
        intervalIntegral.integral_const]
      change _ + (t - s) * δ = _
      ring
    have hL : 0 < L := by
      rw [hLform]
      exact add_pos_of_nonneg_of_pos hA0 (mul_pos hδ (sub_pos.mpr hst'))
    let c : ℝ → ℝ := fun u => L / (g (R u) + δ)
    have hc (u : ℝ) : 0 < c u := div_pos hL (by linarith [hg0 (R u)])
    let ρ : ℝ → Measure (HKSpace m) := mu ∘ R
    let η : ℝ → HKSpace m → ℝ := fun u x => c u * xi (R u) x
    let w : ℝ → HKSpace m → HKSpace m := fun u x => c u • v (R u) x
    have henergy : (fun u => hkPairEnergySq lam (ρ u) (η u) (w u))
        =ᵐ[volume.restrict S] (fun u => ENNReal.ofReal (c u ^ 2) * E (R u)) := by
      filter_upwards [ae_restrict_mem hS] with u hu
      exact hscale _ _ _ _ (hslice _ (hJS (hRmem u hu))).1 (hslice _ (hJS (hRmem u hu))).2
    have hweak' : PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.HKWeakEquation
        lam ρ η w := by
      refine ⟨fun u hu => hweak.1 (R u) (hJS (hRmem u hu)), ?_⟩
      intro f hf hfc
      obtain ⟨hfAC, hfAE⟩ := hweak.2 f hf hfc
      refine ⟨hRcomp _ (hfAC.mono ?_), ?_⟩
      · simpa only [Set.uIcc_of_le hst'.le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hJS
      filter_upwards [ae_restrict_mem hS, htransfer hfAE, hRder] with u hu hfD hD
      rcases hfD with ⟨hvInt, hξInt, hder⟩
      let T : HKSpace m → ℝ := fun x => (1 - lam) * fderiv ℝ f x (v (R u) x)
      let B : HKSpace m → ℝ := fun x => lam * f x * xi (R u) x
      have hT (x : HKSpace m) : (1 - lam) * fderiv ℝ f x (w u x) = c u * T x := by
        change (1 - lam) * fderiv ℝ f x (c u • v (R u) x) = _
        rw [ContinuousLinearMap.map_smul]
        change (1 - lam) * (c u * fderiv ℝ f x (v (R u) x)) = c u * ((1 - lam) * fderiv ℝ f x (v (R u) x))
        ring
      have hB (x : HKSpace m) : lam * f x * η u x = c u * B x := by dsimp [B, η]; ring
      change Integrable (fun x => (1 - lam) * fderiv ℝ f x (w u x)) (ρ u) ∧
        Integrable (fun x => lam * f x * η u x) (ρ u) ∧ _
      simp only [hT, hB, integral_const_mul]
      refine ⟨hvInt.const_mul _, hξInt.const_mul _, ?_⟩
      have hchain := hder.comp u hD.hasDerivWithinAt (fun z hz => hJS (hRmem z hz))
      change HasDerivWithinAt (fun z => ∫ x, f x ∂ρ z)
        (((∫ x, T x ∂ρ u) + ∫ x, B x ∂ρ u) * c u) S u at hchain
      convert hchain using 1 <;> ring
    have htan' : ∀ᵐ u ∂volume.restrict S, HKTangent lam (ρ u) (η u) (w u) := by
      filter_upwards [ae_restrict_mem hS, htransfer htangent, henergy] with u hu htan hEu
      obtain ⟨hξm, hvm⟩ := hslice (R u) (hJS (hRmem u hu))
      have hηm : Measurable (η u) := hξm.const_mul _
      have hwm : Measurable (w u) := by dsimp [w]; fun_prop
      refine ⟨fun _ => hηm.aestronglyMeasurable, fun _ => hwm.aestronglyMeasurable, ?_, ?_⟩
      · change hkPairEnergySq lam (ρ u) (η u) (w u) < ⊤
        rw [hEu]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htan.2.2.1
      intro e he
      obtain ⟨f, hf, hfc, herr⟩ := htan.2.2.2 (e / c u ^ 2) (div_pos he (by positivity))
      have hd := hf.differentiable (by simp)
      let G : (HKSpace m → ℝ) → HKSpace m → HKSpace m :=
        PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.hkGradient
      have hgrad (x : HKSpace m) : G (fun y => c u * f y) x = c u • G f x := by
        unfold G PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.hkGradient
        rw [fderiv_const_mul (hd x), ← ContinuousLinearEquiv.map_smul]
        congr 1
      have hgradm : Measurable (G f) := by
        have hfd := hf.continuous_fderiv (by simp)
        apply Continuous.measurable
        unfold G PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.hkGradient
        apply (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        apply continuous_pi
        intro k
        fun_prop
      refine ⟨fun x => c u * f x, hf.const_smul (c u), hfc.mul_left, ?_⟩
      have h1 : (fun x => η u x - c u * f x) = fun x => c u * (xi (R u) x - f x) := by
        funext x
        dsimp [η]
        ring
      have h2 : (fun x => w u x - G (fun y => c u * f y) x) =
          fun x => c u • (v (R u) x - G f x) := by
        funext x
        rw [hgrad, smul_sub]
      change hkPairEnergySq lam (ρ u) (fun x => η u x - c u * f x)
        (fun x => w u x - G (fun y => c u * f y) x) < ENNReal.ofReal e
      rw [h1, h2, hscale _ _ _ _ (hξm.sub hf.continuous.measurable) (hvm.sub hgradm)]
      have hcsq : 0 < c u ^ 2 := by positivity
      have hcsq' : ENNReal.ofReal (c u ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hcsq).ne'
      calc
        _ < ENNReal.ofReal (e / c u ^ 2) * ENNReal.ofReal (c u ^ 2) := by
          rw [mul_comm]
          exact ENNReal.mul_lt_mul_left hcsq' ENNReal.ofReal_ne_top herr
        _ = ENNReal.ofReal e := by
          rw [ENNReal.ofReal_div_of_pos hcsq, ENNReal.div_mul_cancel hcsq' ENNReal.ofReal_ne_top]
    have hEm' : AEMeasurable (fun u => hkPairEnergySq lam (ρ u) (η u) (w u)) (volume.restrict S) := by
      have hEr : AEMeasurable (E ∘ R) (volume.restrict S) :=
        (hEmeas.mono_ac (hRac.trans (Measure.absolutelyContinuous_of_le hν))).comp_measurable hRm
      have hgr : AEMeasurable (fun u => g (R u)) (volume.restrict S) :=
        Real.continuous_sqrt.measurable.comp_aemeasurable hEr.ennreal_toReal
      have hcm : AEMeasurable c (volume.restrict S) :=
        aemeasurable_const.div (hgr.add aemeasurable_const)
      exact ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hcm.pow_const (2 : ℕ))).mul hEr).congr henergy.symm
    have hdist : hkDistanceSq lam (mu s) (mu t) ≤ hkAction lam ρ η w := by
      unfold hkDistanceSq
      exact sInf_le ⟨ρ, η, w, congrArg mu hR0, congrArg mu hR1, ⟨hweak', htan'⟩, hEm', rfl⟩
    refine hdist.trans ?_
    change (∫⁻ u in S, hkPairEnergySq lam (ρ u) (η u) (w u)) ≤ ENNReal.ofReal (L ^ 2)
    have hpoint : ∀ᵐ u ∂volume.restrict S,
        hkPairEnergySq lam (ρ u) (η u) (w u) ≤ ENNReal.ofReal (L ^ 2) := by
      filter_upwards [henergy, htransfer hEeq] with u hu he
      change ENNReal.ofReal (g (R u) ^ 2) = E (R u) at he
      rw [hu, ← he, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      have hcg : c u * g (R u) ≤ L := by
        dsimp [c]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith [hg0 (R u)])).2
        nlinarith [mul_nonneg hL.le hδ.le]
      nlinarith [mul_nonneg (hc u).le (hg0 (R u))]
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (L ^ 2) := lintegral_mono_ae hpoint
      _ = _ := by simp [S, Measure.restrict_apply, Real.volume_Icc]
  let D : ℝ≥0∞ := hkDistanceSq lam (mu s) (mu t) ^ (1 / 2 : ℝ)
  let A : ℝ := ∫ r in s..t, g r
  have hD (δ : ℝ) (hδ : 0 < δ) : D ≤ ENNReal.ofReal (A + δ * (t - s)) := by
    have hLform : (∫ r in s..t, g r + δ) = A + δ * (t - s) := by
      rw [intervalIntegral.integral_add hgd intervalIntegrable_const, intervalIntegral.integral_const]
      change A + (t - s) * δ = _
      ring
    have hL0 : 0 ≤ A + δ * (t - s) := add_nonneg hA0 (mul_nonneg hδ.le (sub_nonneg.mpr hst))
    have hh := ENNReal.rpow_le_rpow (hbound δ hδ) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [hLform, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_nonneg hL0] at hh
  have hDfin : D ≠ ⊤ := ((hD 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
  have hDA : D.toReal ≤ A := by
    apply le_of_forall_pos_le_add
    intro e he
    have hd : 0 < t - s := sub_pos.mpr hst'
    have H := hD (e / (t - s)) (div_pos he hd)
    rw [div_mul_cancel₀ _ hd.ne'] at H
    have H' := (ENNReal.toReal_le_toReal hDfin ENNReal.ofReal_ne_top).2 H
    rwa [ENNReal.toReal_ofReal (add_nonneg hA0 he.le)] at H'
  change (D : EReal) ≤ (A : EReal)
  have heq : ((ENNReal.ofReal A : ℝ≥0∞) : EReal) = (A : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hA0]
  rw [← heq, EReal.coe_ennreal_le_coe_ennreal_iff, ← ENNReal.ofReal_toReal hDfin]
  exact ENNReal.ofReal_le_ofReal hDA
  /- @proof-region region.target-node.session.c99724101fa30f2e end -/

end

end Statlib.Imported

