import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1367646876_01390ce1_b98a87b9
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_2830279656_f3b6aeb8_72bce1dc
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_790005698_318537ad_f1952746
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5b9be9ff3e294584a0ce
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_58304858c9e74c54a473
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_afe69378fa0f4f1fb43c

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22




open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem privacy_histogram_upper_f743c9e3 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 (0 : ℝ≥0∞)))
    (R a : ℝ) (hR : 0 < R) (ha : 0 < a),
    let P0 : Measure X := (P theta0 : Measure X)
    let scale : ℕ → ℝ := sigma epsilon delta
    let q : Vec p → ℝ := qZero P0 score
    let C : ℝ≥0∞ := projectiveBenchmark P0 score J W kappa 0
    let window : ℕ → Set (Vec p) := fun n => neighborhood theta0 q (scale n) R
    ∃ (part : PositivePartition P0) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
      (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts part (M n)) ∧
      Filter.limsup (fun n : ℕ => ENNReal.ofReal ((scale n ^ 2)⁻¹) *
        (⨆ theta : {theta : Vec p // theta ∈ window n}, risk P psi W (M n) theta.val)) atTop ≤
        C + ENNReal.ofReal a := by
  /- @proof-region region.target-node.session.bcc06fa03fd90adc begin -/
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2
    hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa hgamma htau
    hkappaLimit hlambdaLimit R a hR ha
  dsimp only
  obtain ⟨hDensInt, hTangInt, hExpansion, hCentered, hInjective, ⟨c, B, hc, hB, hNorm⟩,
    hCompact⟩ := first_order_dqm_01390ce1 Theta hopen theta0 hzero P mu density hdensity
      score hscore hscoreL2 hdqm hFisher
  have hEndpoint := (PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.paper_fd15edea3fe345489d38a70cd2606bb2
    Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
    psi J hJ W hW kappa hkappa).1
  let ep : ℕ → ℝ := fun n => if n = 0 then 0 else epsilon n
  let de : ℕ → ℝ := fun n => if n = 0 then 0 else delta n
  have hposN : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hposTau : ∀ᶠ n : ℕ in atTop, 0 < tau epsilon delta n := htau.eventually_gt_atTop 0
  have hposGamma : ∀ᶠ n : ℕ in atTop, 0 < gamma (epsilon n) (delta n) := by
    filter_upwards [hposN, hposTau] with n hn ht
    change 0 < (n : ℝ) * gamma (epsilon n) (delta n) at ht
    exact pos_of_mul_pos_right ht (by positivity)
  have hCalHyp : ∀ n, 0 ≤ ep n ∧ de n ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    by_cases hn : n = 0
    · simp [ep, de, hn]
    · simpa [ep, de, hn] using hprivacy n (Nat.pos_of_ne_zero hn)
  have hEqGamma : (fun n => gamma (epsilon n) (delta n)) =ᶠ[atTop]
      (fun n => gamma (ep n) (de n)) := by
    filter_upwards [hposN] with n hn
    simp [ep, de, ne_of_gt hn]
  have hEqKappa : kappaSeq epsilon delta =ᶠ[atTop] kappaSeq ep de := by
    filter_upwards [hposN] with n hn
    simp [kappaSeq, ep, de, ne_of_gt hn]
  have hposGamma' : ∀ᶠ n : ℕ in atTop, 0 < gamma (ep n) (de n) := by
    filter_upwards [hposGamma, hEqGamma] with n hp he
    exact he ▸ hp
  obtain ⟨r, hr, hrLim, hCal⟩ :=
    PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.paper_7a89bef7e52a424494ded6432486883a
      ep de hCalHyp kappa hkappa (hgamma.congr' hEqGamma) hposGamma'
      (hkappaLimit.congr' hEqKappa)
  let g : ℕ → ℝ := fun n => gamma (epsilon n) (delta n)
  let s : ℕ → ℝ := sigma epsilon delta
  let t : ℕ → ℝ := tau epsilon delta
  let v : ℕ → ℝ := fun n => r n * (t n * s n)
  have hLam : Tendsto (fun n : ℕ => (n : ℝ) * g n ^ 2) atTop (𝓝 0) := by
    have H := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlambdaLimit
    simp only [Function.comp_def, ENNReal.toReal_zero] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  have hS : Tendsto s atTop (𝓝 0) := by
    have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have ht : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) := htau.inv_tendsto_atTop
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.add (ht.pow 2))
    simpa [s, t, sigma, Function.comp_def, inv_pow] using H
  have hSn (n : ℕ) (hn : 0 < n) : 0 < s n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold s sigma
    positivity
  have hTS : Tendsto (fun n => t n * s n) atTop (𝓝 1) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp (hOne.add hLam)
    simp only [Function.comp_def, add_zero, Real.sqrt_one] at H
    refine H.congr' ?_
    filter_upwards [hposN, hposTau] with n hn ht
    have ht' : 0 < t n := ht
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (s n) ^ 2 = (n : ℝ)⁻¹ + ((t n) ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
    have he : (t n * s n) ^ 2 = 1 + (n : ℝ) * g n ^ 2 := by
      rw [mul_pow, hs, mul_add, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ht'))]
      rw [show t n = (n : ℝ) * g n from rfl]
      field_simp
      <;> ring
    rw [← he, Real.sqrt_sq (mul_nonneg ht'.le (hSn n hn).le)]
  have hV : Tendsto v atTop (𝓝 1) := by simpa [v] using hrLim.mul hTS
  have hNoise : Tendsto (fun n : ℕ => r n * g n * Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * g n ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hLam
    have H' : Tendsto (fun n : ℕ => g n * Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      refine H.congr' ?_
      filter_upwards [hposGamma] with n hn
      have hg : 0 ≤ g n := hn.le
      rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)), Real.sqrt_sq hg, mul_comm]
    simpa [mul_assoc] using hrLim.mul H'
  let P0 : Measure X := (P theta0 : Measure X)
  let q : Vec p → ℝ := qZero P0 score
  let C : ℝ≥0∞ := projectiveBenchmark P0 score J W kappa 0
  let T : ℝ := R / c
  have hT : 0 < T := div_pos hR hc
  have hBound (h : Vec p) (hh : q h ≤ R) : ‖h‖ ≤ T := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact (hNorm h).1.trans hh
  have hOpenN : {d : Vec p | theta0 + d ∈ Theta} ∈ 𝓝 (0 : Vec p) := by
    have H : Tendsto (fun d : Vec p => theta0 + d) (𝓝 0) (𝓝 theta0) := by
      simpa using (tendsto_const_nhds.add (tendsto_id : Tendsto (id : Vec p → Vec p) (𝓝 0) (𝓝 0)) :
        Tendsto (fun d : Vec p => theta0 + id d) (𝓝 0) (𝓝 (theta0 + 0)))
    exact H.eventually (hopen.mem_nhds hzero)
  rw [nhdsWithin_eq_nhds.mpr hOpenN] at hExpansion
  have hRem := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hJ.hasFDerivAt (hopen.mem_nhds hzero))
  have hUniform (f : Vec p → Prop) (hf : ∀ᶠ d in 𝓝 (0 : Vec p), f d) :
      ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R → f (s n • h) := by
    obtain ⟨d, hd, hfit⟩ := Metric.eventually_nhds_iff.mp hf
    have hsT : Tendsto (fun n => s n * T) atTop (𝓝 0) := by
      simpa using hS.mul (tendsto_const_nhds (x := T))
    filter_upwards [hposN, hsT.eventually_lt_const hd] with n hn hsmall
    intro h hh
    apply hfit
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hSn n hn)]
    exact (mul_le_mul_of_nonneg_left (hBound h hh) (hSn n hn).le).trans_lt hsmall
  have hIn : ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R → theta0 + s n • h ∈ Theta :=
    hUniform _ hOpenN
  have hScaleQ (d : ℝ) (h : Vec p) : q (d • h) = |d| * q h := by
    have he (x : X) : scoreEval score (d • h) x = d * scoreEval score h x := by
      simp [scoreEval, Finset.mul_sum, mul_assoc]
    simp only [q, qZero, he, abs_mul, integral_const_mul]
    ring
  have hVBall : ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R → q (v n • h) ≤ 2 * R := by
    filter_upwards [hV.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
      hV.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with n hpos hlt
    intro h hh
    rw [hScaleQ, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hh hpos.le).trans (mul_le_mul_of_nonneg_right hlt.le hR.le)
  let target : ℕ → Vec p → Vec m := fun n h => (s n)⁻¹ • (psi (theta0 + s n • h) - psi theta0)
  have hTarget (e : ℝ) (he : 0 < e) :
      ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R → ‖target n h - J (v n • h)‖ ≤ e := by
    have htol : 0 < e / (2 * T) := by positivity
    have hclose : ∀ᶠ n in atTop, |1 - v n| < e / (2 * (‖J‖ * T + 1)) := by
      have H := (tendsto_const_nhds (x := (1 : ℝ))).sub hV
      have H' := H.abs
      simp only [sub_self, abs_zero] at H'
      exact H'.eventually_lt_const (by positivity)
    filter_upwards [hposN, hUniform _ (hRem.def htol), hclose] with n hn hErr hnear
    intro h hh
    have hs0 := hSn n hn
    have heq : target n h - J h = (s n)⁻¹ • (psi (theta0 + s n • h) - psi theta0 - J (s n • h)) := by
      rw [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    have h₁ : ‖target n h - J h‖ ≤ e / 2 := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
      calc
        _ ≤ (s n)⁻¹ * (e / (2 * T) * ‖s n • h‖) := mul_le_mul_of_nonneg_left (hErr h hh) (by positivity)
        _ = (e / (2 * T)) * ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          field_simp
        _ ≤ (e / (2 * T)) * T := mul_le_mul_of_nonneg_left (hBound h hh) htol.le
        _ = e / 2 := by field_simp
    have hJbound : ‖J h‖ ≤ ‖J‖ * T := (J.le_opNorm h).trans
      (mul_le_mul_of_nonneg_left (hBound h hh) (norm_nonneg _))
    have h₂ : ‖J h - J (v n • h)‖ ≤ e / 2 := by
      have hdiff : J h - J (v n • h) = (1 - v n) • J h := by
        rw [map_smul, sub_smul, one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (e / (2 * (‖J‖ * T + 1))) * (‖J‖ * T + 1) :=
          mul_le_mul hnear.le (by linarith) (norm_nonneg _) (by positivity)
        _ = e / 2 := by field_simp
    calc
      _ ≤ ‖target n h - J h‖ + ‖J h - J (v n • h)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (target n h - J h) (J h - J (v n • h))
      _ ≤ e := by linarith
  classical
  let basePart : PositivePartition P0 := {
    size := 1
    label := fun _ => 0
    measurable_label := measurable_const
    positive := by
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change 0 < (P theta0 : Measure X).real ((fun _ : X => (0 : Fin 1)) ⁻¹' {0})
      simp [Measure.real] }
  by_cases hC : C = ⊤
  · let M : (n : ℕ) → Kernel (Fin n → X) (Vec m) := fun _ => Kernel.const _ (Measure.dirac (psi theta0))
    refine ⟨basePart, M, ?_, ?_⟩
    swap
    · change _ ≤ C + ENNReal.ofReal a
      simp [hC]
    intro n hn
    refine ⟨⟨by dsimp [M]; infer_instance, ?_⟩,
      ⟨Kernel.const _ (Measure.dirac (psi theta0)), inferInstance, fun _ => rfl⟩⟩
    intro x y A _ _
    have hE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (epsilon n)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using Real.exp_le_exp.mpr (hprivacy n hn).1)
    change Measure.dirac (psi theta0) A ≤ ENNReal.ofReal (Real.exp (epsilon n)) *
      Measure.dirac (psi theta0) A + ENNReal.ofReal (delta n)
    simpa only [one_mul] using (mul_le_mul_right' hE (Measure.dirac (psi theta0) A)).trans le_self_add
  let D : ℝ≥0∞ := C + ENNReal.ofReal (a / 2)
  have hCD : C < D := by
    simpa [D] using ENNReal.add_lt_add_left hC ((ENNReal.ofReal_pos.mpr (by positivity : 0 < a / 2)))
  have hDlt : D < C + ENNReal.ofReal a := by
    apply ENNReal.add_lt_add_left hC
    have hh : 0 < a / 2 := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < a)).mpr (by linarith)
  have hInf : (⨅ part : PositivePartition P0, partitionBenchmark part score J W kappa 0 (2 * R)) ≤ C := by
    unfold C projectiveBenchmark
    rw [if_neg (by simp : (0 : ℝ≥0∞) ≠ ⊤)]
    have H := le_iSup (fun b : {b : ℝ // 0 < b} =>
      ⨅ part : PositivePartition P0, partitionBenchmark part score J W kappa (0 : ℝ≥0∞).toReal b.val)
      ⟨2 * R, by positivity⟩
    simpa only [ENNReal.toReal_zero] using H
  obtain ⟨part, hPart⟩ := iInf_lt_iff.mp (hInf.trans_lt hCD)
  unfold partitionBenchmark at hPart
  obtain ⟨K', hK⟩ := iInf_lt_iff.mp hPart
  let K : Kernel (CountSpace part.size) (Vec m) := K'.val
  have hKpriv : profilePrivate kappa K := K'.property
  letI : IsMarkovKernel K := hKpriv.1
  let cell : Fin part.size → Set X := fun j => part.label ⁻¹' {j}
  have hCell (j : Fin part.size) : MeasurableSet (cell j) :=
    part.measurable_label (by simp)
  have hCover : (⋃ j ∈ (Finset.univ : Finset (Fin part.size)), cell j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ, iff_true]
    exact ⟨part.label x, rfl⟩
  have hDisj : (↑(Finset.univ : Finset (Fin part.size)) : Set (Fin part.size)).Pairwise
      (Function.onFun Disjoint cell) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((show part.label x = i from hi).symm.trans (show part.label x = j from hj))
  have hSumShift (h : Vec p) : ∑ j, cellShift part score h j = 0 := by
    have H := integral_biUnion_finset (f := scoreEval score h) (μ := P0) Finset.univ
      (fun j _ => hCell j) hDisj (fun j _ => (hCentered h).1.integrableOn)
    rw [hCover, Measure.restrict_univ, (hCentered h).2] at H
    exact H.symm
  let shift : Vec p → CountSpace part.size := fun h => ⟨cellShift part score h, hSumShift h⟩
  have hGaussian (h : Vec p) : gaussianCount part score 0 h = Measure.dirac (shift h) := by
    let independent : Measure (Fin part.size → ℝ) := Measure.pi
      (fun j : Fin part.size => gaussianReal 0 ⟨cellProb part j, (part.positive j).le⟩)
    have hMap : (fun u : Fin part.size → ℝ => fun i : Fin part.size =>
        Real.sqrt (1 + (0 : ℝ)) * cellShift part score h i +
        Real.sqrt 0 * (u i - cellProb part i * ∑ j, u j)) = fun _ => (shift h).val := by
      funext u i
      simp [shift]
    change Measure.comap Subtype.val (Measure.map _ independent) = _
    rw [hMap, Measure.map_const, measure_univ, one_smul]
    have hmeas : MeasurableSet {z : Fin part.size → ℝ | (∑ j, z j) = 0} := by
      apply IsClosed.measurableSet
      exact isClosed_eq (by fun_prop) continuous_const
    have hemb : MeasurableEmbedding (Subtype.val : CountSpace part.size → Fin part.size → ℝ) :=
      MeasurableEmbedding.subtype_coe hmeas
    ext A hA
    rw [hemb.comap_apply, Measure.dirac_apply' _ (hemb.measurableSet_image.mpr hA), Measure.dirac_apply' _ hA]
    have he : (shift h).val ∈ (Subtype.val : CountSpace part.size → Fin part.size → ℝ) '' A ↔
        shift h ∈ A := by
      constructor
      · rintro ⟨z, hz, he⟩
        exact (Subtype.ext he : z = shift h) ▸ hz
      · intro hz
        exact ⟨shift h, hz, rfl⟩
    by_cases hb : shift h ∈ A
    · simp [Set.indicator, hb, he.mpr hb]
    · simp [Set.indicator, hb, not_congr he |>.mpr hb]
  have hIdeal (h : Vec p) (hh : q h ≤ 2 * R) :
      ∫⁻ z, loss W z (J h) ∂(K (shift h)) ≤ D := by
    have H := (le_iSup (fun u : {u : Vec p // q u ≤ 2 * R} =>
      ∫⁻ b, ∫⁻ z, loss W z (J u.val) ∂(K b) ∂(gaussianCount part score 0 u.val)) ⟨h, hh⟩).trans hK.le
    simpa only [hGaussian, lintegral_dirac] using H
  let prob : Vec p → Fin part.size → ℝ := fun θ j => (P θ : Measure X).real (cell j)
  have hProbSum (θ : Vec p) : ∑ j, prob θ j = 1 := by
    have H := measure_biUnion_finset (μ := (P θ : Measure X)) hDisj (fun j _ => hCell j)
    rw [hCover, measure_univ] at H
    change ∑ j, ((P θ : Measure X) (cell j)).toReal = 1
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), ← H, ENNReal.toReal_one]
  have hProb (θ : Vec p) (hθ : θ ∈ Theta) (j : Fin part.size) :
      prob θ j = ∫ x in cell j, density θ x ∂mu := by
    change ((P θ : Measure X) (cell j)).toReal = _
    rw [(hdensity θ hθ).2.2, withDensity_apply _ (hCell j),
      ← ofReal_integral_eq_lintegral_ofReal (hDensInt θ hθ).integrableOn
        (ae_restrict_of_ae (hdensity θ hθ).2.1), ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hdensity θ hθ).2.1)
  have hShiftMu (d : Vec p) (j : Fin part.size) : cellShift part score d j =
      ∫ x in cell j, scoreEval score d x * density theta0 x ∂mu := by
    let f := fun x : X => Real.toNNReal (density theta0 x)
    have hd0 : Measurable (density theta0) := (hdensity theta0 hzero).1
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hPm : P0 = mu.withDensity (fun x => (f x : ℝ≥0∞)) := (hdensity theta0 hzero).2.2
    change ∫ x in cell j, scoreEval score d x ∂P0 = _
    rw [hPm, setIntegral_withDensity_eq_setIntegral_smul hf _ (hCell j)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := cell j) (hdensity theta0 hzero).2.1] with x hx
    change ((f x : ℝ) * scoreEval score d x) = _
    rw [show (f x : ℝ) = density theta0 x from Real.coe_toNNReal _ hx, mul_comm]
  have hLinShift (b : ℝ) (d : Vec p) (j : Fin part.size) :
      cellShift part score (b • d) j = b * cellShift part score d j := by
    have he (x : X) : scoreEval score (b • d) x = b * scoreEval score d x := by
      simp [scoreEval, Finset.mul_sum, mul_assoc]
    simp [cellShift, he, integral_const_mul]
  let rem : Vec p → X → ℝ := fun d x => density (theta0 + d) x - density theta0 x -
    scoreEval score d x * density theta0 x
  have hBias (d : Vec p) (hd : theta0 + d ∈ Theta) (j : Fin part.size) :
      |prob (theta0 + d) j - prob theta0 j - cellShift part score d j| ≤
        ∫ x, |rem d x| ∂mu := by
    have hi : Integrable (rem d) mu := ((hDensInt _ hd).sub (hDensInt _ hzero)).sub (hTangInt d)
    let diff : X → ℝ := fun x => density (theta0 + d) x - density theta0 x
    have hdiff : Integrable diff mu := (hDensInt _ hd).sub (hDensInt _ hzero)
    rw [hProb _ hd, hProb _ hzero, hShiftMu,
      ← integral_sub (hDensInt _ hd).integrableOn (hDensInt _ hzero).integrableOn]
    change |(∫ x in cell j, diff x ∂mu) - (∫ x in cell j, _ ∂mu)| ≤ _
    rw [← integral_sub hdiff.integrableOn (hTangInt d).integrableOn]
    calc
      _ ≤ ∫ x in cell j, |rem d x| ∂mu := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := mu.restrict (cell j)) (rem d)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _) hi.abs
  have hDfin : D < ⊤ := hDlt.trans_le le_top
  let BB : ℝ := 2 * ‖J‖ * T + 1
  obtain ⟨clip, rad, d, A, hclip, hrad, hd, hA, hRadial, hTransfer⟩ :=
    profile_count_bounded_loss_transfer_318537ad W hW kappa hkappa BB (by dsimp [BB]; positivity)
      D hDfin (a / 4) (by positivity)
  let eta : ℕ → ℝ := fun n => r n * g n
  have heta (n : ℕ) (hn : 0 < n) : 0 ≤ eta n := by
    have he : 1 ≤ Real.exp (epsilon n) := by simpa using Real.exp_monotone (hprivacy n hn).1
    have hde := (hprivacy n hn).2.1
    exact mul_nonneg (hr n) (show 0 ≤ Real.exp (epsilon n) - 1 + delta n by linarith)
  let unit : Fin part.size → Fin part.size → ℝ := fun i j => if i = j then 1 else 0
  have hu (i : Fin part.size) : ∑ j, unit i j = 1 := by simp [unit, Finset.sum_ite_eq]
  have hCountEq {n : ℕ} (x : Fin n → X) (j : Fin part.size) :
      (counts part x j : ℝ) = ∑ i : Fin n, unit (part.label (x i)) j := by
    simp [counts, unit, ← Finset.sum_filter]
  have hCountSum {n : ℕ} (x : Fin n → X) : ∑ j, counts part x j = n := by
    exact_mod_cast (show (∑ j, (counts part x j : ℝ)) = (n : ℝ) by
      simp only [hCountEq]
      rw [Finset.sum_comm]
      simp [hu])
  have hCountMeas (n : ℕ) : Measurable (counts part : (Fin n → X) → Fin part.size → ℕ) := by
    apply measurable_pi_lambda
    intro j
    have H (i : Fin n) : Measurable (fun x : Fin n → X => if part.label (x i) = j then (1 : ℕ) else 0) :=
      Measurable.ite ((measurableSet_singleton j).preimage (part.measurable_label.comp (measurable_pi_apply i)))
        measurable_const measurable_const
    have he (x : Fin n → X) : counts part x j = ∑ i : Fin n, if part.label (x i) = j then 1 else 0 := by
      simp [counts, ← Finset.sum_filter]
    simp only [he]
    fun_prop
  let hist (n : ℕ) (N : Fin part.size → ℕ) : CountSpace part.size :=
    if hN : (∑ j, N j) = n then
      ⟨fun j => eta n * ((N j : ℝ) - (n : ℝ) * prob theta0 j), by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hProbSum, mul_one,
          ← Nat.cast_sum, hN, sub_self, mul_zero]⟩
    else ⟨0, by simp⟩
  have hhist (n : ℕ) (x : Fin n → X) (j : Fin part.size) :
      (hist n (counts part x)).val j = eta n * ((counts part x j : ℝ) - (n : ℝ) * prob theta0 j) := by
    simp [hist, hCountSum]
  have hAdjCount {n : ℕ} (x y : Fin n → X) (hxy : Adjacent x y) :
      ∑ j, |(counts part x j : ℝ) - (counts part y j : ℝ)| ≤ 2 := by
    by_cases he : x = y
    · simp [he]
    have hx : ∃ i, x i ≠ y i := by
      by_contra! H
      exact he (funext H)
    obtain ⟨i, hi⟩ := hx
    have hdiff (j : Fin part.size) : (counts part x j : ℝ) - (counts part y j : ℝ) =
        unit (part.label (x i)) j - unit (part.label (y i)) j := by
      rw [hCountEq, hCountEq, ← Finset.sum_sub_distrib,
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      have h0 : ∑ l ∈ Finset.univ.erase i, (unit (part.label (x l)) j - unit (part.label (y l)) j) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        have hsame : x l = y l := by
          by_contra hne
          exact (Finset.mem_erase.mp hl).1 (hxy l i hne hi)
        simp [hsame]
      rw [h0, zero_add]
    simp only [hdiff]
    calc
      _ ≤ ∑ j, (unit (part.label (x i)) j + unit (part.label (y i)) j) := by
        apply Finset.sum_le_sum
        intro j _
        have hx0 : 0 ≤ unit (part.label (x i)) j := by unfold unit; split <;> norm_num
        have hy0 : 0 ≤ unit (part.label (y i)) j := by unfold unit; split <;> norm_num
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 := by rw [Finset.sum_add_distrib, hu, hu]; norm_num
  have hSens (n : ℕ) (hn : 0 < n) (x y : Fin n → X) (hxy : Adjacent x y) :
      countDist (hist n (counts part x)) (hist n (counts part y)) ≤ eta n := by
    simp only [countDist, hhist, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (heta n hn), ← Finset.mul_sum]
    calc
      _ ≤ (1 / 2 : ℝ) * (eta n * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAdjCount x y hxy) (heta n hn)) (by norm_num)
      _ = _ := by ring
  have hPhi : Monotone (phi kappa) := by
    intro x y hxy
    by_cases hk : kappa = 0
    · simpa [phi, hk] using hxy
    · have H := Real.exp_monotone (mul_le_mul_of_nonneg_left hxy hkappa.1)
      simpa only [phi, if_neg hk] using div_le_div_of_nonneg_right (sub_le_sub_right H 1) hkappa.1
  let out (n : ℕ) (z : Vec m) := psi theta0 + s n • clip z
  have hout (n : ℕ) : Measurable (out n) := by
    dsimp [out]
    fun_prop
  let Kout (n : ℕ) := K.map (out n)
  let H (n : ℕ) : Kernel (Fin part.size → ℕ) (Vec m) :=
    (Kout n).comap (hist n) Measurable.of_discrete
  let M (n : ℕ) : Kernel (Fin n → X) (Vec m) := (H n).comap _ (hCountMeas n)
  have hHM (n : ℕ) : IsMarkovKernel (H n) := by
    letI : IsMarkovKernel (Kout n) := Kernel.IsMarkovKernel.map K (hout n)
    exact Kernel.IsMarkovKernel.comap _ _
  have hMval (n : ℕ) (x : Fin n → X) : M n x = Measure.map (out n) (K (hist n (counts part x))) := by
    simp only [M, H, Kout, Kernel.comap_apply, Kernel.map_apply _ (hout n)]
  refine ⟨part, M, ?_, ?_⟩
  · intro n hn
    letI : IsMarkovKernel (H n) := hHM n
    refine ⟨⟨Kernel.IsMarkovKernel.comap _ _, ?_⟩,
      ⟨H n, hHM n, fun x => Kernel.comap_apply _ _ _⟩⟩
    intro x y S hxy hSmeas
    rw [hMval, hMval, Measure.map_apply (hout n) hSmeas, Measure.map_apply (hout n) hSmeas]
    let dist := countDist (hist n (counts part x)) (hist n (counts part y))
    have hb : dist ≤ eta n := hSens n hn x y hxy
    have hc0 := hCal n
    have hc1 : Real.exp (kappa * eta n) ≤ Real.exp (epsilon n) := by
      simpa [eta, g, ep, de, ne_of_gt hn] using hc0.1
    have hc2 : (1 - kappa) * phi kappa (eta n) ≤ delta n := by
      have hd0 := hc0.2
      change (1 - kappa) * phi kappa (r n * gamma (ep n) (de n)) ≤ de n at hd0
      simpa [eta, g, ep, de, ne_of_gt hn] using hd0
    refine (hKpriv.2 (hist n (counts part x)) (hist n (counts part y)) _
      (hSmeas.preimage (hout n))).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        ((Real.exp_monotone (mul_le_mul_of_nonneg_left hb hkappa.1)).trans hc1)) _
    · exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hPhi hb) (sub_nonneg.mpr hkappa.2)).trans hc2)
  have hLossMeas (w : Vec m) : Measurable (fun z : Vec m => loss W z w) := by
    unfold loss
    fun_prop
  have hAff (n : ℕ) (hn : 0 < n) (h : Vec p) (z : Vec m) :
      loss W (out n z) (psi (theta0 + s n • h)) =
        ENNReal.ofReal (s n ^ 2) * loss W (clip z) (target n h) := by
    have hs0 := (hSn n hn).ne'
    have he : out n z - psi (theta0 + s n • h) = s n • (clip z - target n h) := by
      dsimp [out, target]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0, one_smul]
      abel
    unfold loss
    have he' (j : Fin m) : out n z j - psi (theta0 + s n • h) j =
        s n * (clip z j - target n h j) :=
      congrArg (fun x : Vec m => x j) he
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [he', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let ξ : ℝ := a / (4 * (A + 1))
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let bTol : ℝ := ξ / (2 * ((part.size : ℝ) + 1) * T)
  have hbTol : 0 < bTol := by dsimp [bTol]; positivity
  have hNoise' : Tendsto (fun n => (part.size : ℝ) * (eta n * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa [eta] using (tendsto_const_nhds (x := (part.size : ℝ))).mul hNoise
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (fun _ => bot_le)) ?_
  filter_upwards [hposN, hIn, hVBall, hTarget d hd, hUniform _ (hExpansion.def hbTol),
    hNoise'.eventually_lt_const hξ,
    hV.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
    hV.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with n hn hInside hvBall hTar hSmall hFl hvPos hvLt
  rw [ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨θ, hθ⟩
  rcases hθ with ⟨h, hh, rfl⟩
  let θ : Vec p := theta0 + s n • h
  let ν : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => (P θ : Measure X))
  let F : (Fin n → X) → ℝ := fun x => ∑ j, |(counts part x j : ℝ) - (n : ℝ) * prob θ j|
  obtain ⟨hF0, hFm, hFi, hFluct⟩ : (∀ x, 0 ≤ F x) ∧ Measurable F ∧ Integrable F ν ∧
      (∫ x, F x ∂ν) ≤ (part.size : ℝ) * Real.sqrt (n : ℝ) :=
    histogram_count_fluctuation_f3b6aeb8 P0 part (P θ) n
  have hBoundJ : ‖J (v n • h)‖ ≤ BB := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hvPos]
    have hbJ : ‖J h‖ ≤ ‖J‖ * T := (J.le_opNorm h).trans
      (mul_le_mul_of_nonneg_left (hBound h hh) (norm_nonneg _))
    calc
      _ ≤ 2 * (‖J‖ * T) := mul_le_mul hvLt.le hbJ (norm_nonneg _) (by norm_num)
      _ ≤ BB := by dsimp [BB]; linarith
  have hbias (j : Fin part.size) :
      |eta n * ((n : ℝ) * (prob θ j - prob theta0 j)) - cellShift part score (v n • h) j| ≤
        2 * bTol * T := by
    have he : eta n * ((n : ℝ) * (prob θ j - prob theta0 j)) - cellShift part score (v n • h) j =
        (eta n * (n : ℝ)) * (prob θ j - prob theta0 j - cellShift part score (s n • h) j) := by
      rw [hLinShift (v n), hLinShift (s n)]
      dsimp [v, eta, t, tau, g]
      ring
    have hEn : 0 ≤ eta n * (n : ℝ) := mul_nonneg (heta n hn) (by positivity)
    have hb := hBias (s n • h) (hInside h hh) j
    have hsM : (∫ x, |rem (s n • h) x| ∂mu) ≤ bTol * ‖s n • h‖ := by
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hSmall h hh)
    rw [he, abs_mul, abs_of_nonneg hEn]
    calc
      _ ≤ (eta n * (n : ℝ)) * (bTol * ‖s n • h‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hsM) hEn
      _ = v n * (bTol * ‖h‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hSn n hn)]
        dsimp [v, eta, t, tau, g]
        ring
      _ ≤ 2 * (bTol * T) := mul_le_mul hvLt.le
        (mul_le_mul_of_nonneg_left (hBound h hh) hbTol.le) (by positivity) (by norm_num)
      _ = _ := by ring
  let upper : (Fin n → X) → ℝ := fun x => (eta n * F x + ξ) / 2
  have hu0 (x : Fin n → X) : 0 ≤ upper x := by
    dsimp [upper]
    have := hF0 x
    have := heta n hn
    positivity
  have huM : Measurable upper := by dsimp [upper]; fun_prop
  have huI : Integrable upper ν := by
    simpa only [upper, div_eq_mul_inv] using ((hFi.const_mul (eta n)).add (integrable_const ξ)).mul_const ((2 : ℝ)⁻¹)
  have hdist (x : Fin n → X) : countDist (hist n (counts part x)) (shift (v n • h)) ≤ upper x := by
    have hcoord (j : Fin part.size) : |(hist n (counts part x)).val j - (shift (v n • h)).val j| ≤
        eta n * |(counts part x j : ℝ) - (n : ℝ) * prob θ j| + 2 * bTol * T := by
      have he : (hist n (counts part x)).val j - (shift (v n • h)).val j =
          eta n * ((counts part x j : ℝ) - (n : ℝ) * prob θ j) +
          (eta n * ((n : ℝ) * (prob θ j - prob theta0 j)) - cellShift part score (v n • h) j) := by
        rw [hhist]
        change _ - cellShift part score (v n • h) j = _
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (heta n hn)]
      exact add_le_add le_rfl (hbias j)
    have hsum : (part.size : ℝ) * (2 * bTol * T) ≤ ξ := by
      have hhB : 2 * ((part.size : ℝ) + 1) * T ≠ 0 := by positivity
      have he : 2 * bTol * T = ξ / ((part.size : ℝ) + 1) := by
        dsimp [bTol]
        field_simp
      rw [he, ← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (part.size : ℝ) + 1)).mpr
      linarith
    unfold countDist upper
    calc
      _ ≤ (1 / 2 : ℝ) * (∑ j, (eta n * |(counts part x j : ℝ) - (n : ℝ) * prob θ j| + 2 * bTol * T)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcoord j) (by norm_num)
      _ = (1 / 2 : ℝ) * (eta n * F x + (part.size : ℝ) * (2 * bTol * T)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [F]
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left (add_le_add (le_refl (eta n * F x)) hsum)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
  have hInt : (∫ x, upper x ∂ν) ≤ ξ := by
    have hprod : eta n * (∫ x, F x ∂ν) ≤ ξ := by
      calc
        _ ≤ eta n * ((part.size : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hFluct (heta n hn)
        _ = (part.size : ℝ) * (eta n * Real.sqrt (n : ℝ)) := by ring
        _ ≤ ξ := hFl.le
    unfold upper
    simp only [div_eq_mul_inv, integral_mul_const]
    rw [integral_add (hFi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hUpper : (∫⁻ x, ENNReal.ofReal (upper x) ∂ν) ≤ ENNReal.ofReal ξ := by
    rw [← ofReal_integral_eq_lintegral_ofReal huI (Eventually.of_forall hu0)]
    exact ENNReal.ofReal_le_ofReal hInt
  let L : (Fin n → X) → ℝ≥0∞ := fun x =>
    ∫⁻ z, loss W (clip z) (target n h) ∂(K (hist n (counts part x)))
  have hRisk : risk P psi W (M n) θ = ENNReal.ofReal (s n ^ 2) * ∫⁻ x, L x ∂ν := by
    unfold risk
    change (∫⁻ x, (∫⁻ z, loss W z (psi θ) ∂(M n x)) ∂ν) = _
    have hInner (x : Fin n → X) : (∫⁻ z, loss W z (psi θ) ∂(M n x)) =
        ENNReal.ofReal (s n ^ 2) * L x := by
      rw [hMval, lintegral_map (hLossMeas (psi θ)) (hout n)]
      simp only [θ, hAff n hn h]
      exact lintegral_const_mul' _ _ (by simp)
    simp only [hInner]
    exact lintegral_const_mul' _ _ (by simp)
  change ENNReal.ofReal (s n ^ 2)⁻¹ * risk P psi W (M n) θ ≤ C + ENNReal.ofReal a
  have hs2 : 0 < s n ^ 2 := pow_pos (hSn n hn) _
  rw [hRisk, ENNReal.ofReal_inv_of_pos hs2, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hs2) (by simp), one_mul]
  have hPoint (x : Fin n → X) : L x ≤ D + ENNReal.ofReal (a / 4) +
      ENNReal.ofReal A * ENNReal.ofReal (upper x) := by
    refine (hTransfer K hKpriv (shift (v n • h)) (hist n (counts part x)) (J (v n • h))
      (target n h) hBoundJ (hTar h hh) (hIdeal _ (hvBall h hh))).trans ?_
    exact add_le_add le_rfl (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hdist x)) _)
  have hbudget : A * ξ ≤ a / 4 := by
    have hpos : 0 < 4 * (A + 1) := by positivity
    dsimp [ξ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  calc
    _ ≤ ∫⁻ x, (D + ENNReal.ofReal (a / 4)) + ENNReal.ofReal A * ENNReal.ofReal (upper x) ∂ν :=
      lintegral_mono hPoint
    _ = D + ENNReal.ofReal (a / 4) + ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (upper x) ∂ν) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul' _ _ (by simp), measure_univ, mul_one]
    _ ≤ D + ENNReal.ofReal (a / 4) + ENNReal.ofReal (a / 4) := by
      apply add_le_add le_rfl
      calc
        _ ≤ ENNReal.ofReal A * ENNReal.ofReal ξ := mul_le_mul_left' hUpper _
        _ = ENNReal.ofReal (A * ξ) := (ENNReal.ofReal_mul hA).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget
    _ = C + ENNReal.ofReal a := by
      have h4 : 0 ≤ a / 4 := by positivity
      have h2 : 0 ≤ a / 2 := by positivity
      have he : a / 2 + a / 4 + a / 4 = a := by ring
      have hsplit : ENNReal.ofReal a =
          (ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 4)) + ENNReal.ofReal (a / 4) := by
        conv_lhs => rw [← he]
        rw [ENNReal.ofReal_add (add_nonneg h2 h4) h4, ENNReal.ofReal_add h2 h4]
      rw [hsplit]
      change ((C + ENNReal.ofReal (a / 2)) + ENNReal.ofReal (a / 4)) + ENNReal.ofReal (a / 4) = _
      simp only [add_assoc]
  /- @proof-region region.target-node.session.bcc06fa03fd90adc end -/

end Statlib.Imported

