import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1367646876_01390ce1_b98a87b9
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1532836801_7c557015_d299fa39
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
theorem transition_fixed_upper_df22dd05 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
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
    (lam : ℝ≥0∞) (hlam_pos : 0 < lam) (hlam_finite : lam < ⊤)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a),
    let P0 : Measure X := (P theta0 : Measure X)
    let scale : ℕ → ℝ := sigma epsilon delta
    let window : ℕ → Set (Vec p) := fun n => neighborhood theta0 (qZero P0 score) (scale n) R
    ∃ (part : PositivePartition P0) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
      (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts part (M n)) ∧
      Filter.limsup (fun n : ℕ => ENNReal.ofReal ((scale n ^ 2)⁻¹) *
        (⨆ theta : {theta : Vec p // theta ∈ window n}, risk P psi W (M n) theta.val)) atTop ≤
        (⨅ Q : PositivePartition P0, partitionBenchmark Q score J W kappa lam.toReal R) +
          ENNReal.ofReal a := by
  /- @proof-region region.target-node.session.296fa8b76376b253 begin -/
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2
    hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa lam hlam_pos
    hlam_finite hgamma htau hkappaLimit hlambdaLimit R hR a ha
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let H : Set (Vec p) := {h | qZero P0 score h ≤ R}
  obtain ⟨hint, htan, hL1, hcenter, hinj, hnorm, hcompact⟩ :=
    first_order_dqm_01390ce1 Theta hopen theta0 hzero P mu density hdensity score hscore
      hscoreL2 hdqm hFisher
  have hH : IsCompact H := hcompact R hR.le
  have hgamma_pos : ∀ᶠ n in atTop, 0 < gamma (epsilon n) (delta n) := by
    filter_upwards [(tendsto_atTop.1 htau) 1] with n hn
    have hprod : 0 < (n : ℝ) * gamma (epsilon n) (delta n) :=
      lt_of_lt_of_le zero_lt_one hn
    by_contra! hn'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn')) hprod
  let e' : ℕ → ℝ := fun n => if 0 < n then epsilon n else 0
  let d' : ℕ → ℝ := fun n => if 0 < n then delta n else 0
  have hp' : ∀ n : ℕ, 0 ≤ e' n ∧ d' n ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    by_cases hn : 0 < n
    · simpa [e', d', hn] using hprivacy n hn
    · simp [e', d', hn, Set.mem_Ico]
  have hg' : (fun n => gamma (e' n) (d' n)) =ᶠ[atTop]
      (fun n => gamma (epsilon n) (delta n)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [e', d', hn]
  have hk' : kappaSeq e' d' =ᶠ[atTop] kappaSeq epsilon delta := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [kappaSeq, e', d', hn]
  have hgp' : ∀ᶠ n in atTop, 0 < gamma (e' n) (d' n) := by
    filter_upwards [hg', hgamma_pos] with n he hn
    rwa [he]
  obtain ⟨r, hr, hr_lim, hr_cal⟩ :=
    PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.paper_7a89bef7e52a424494ded6432486883a
      e' d' hp' kappa hkappa ((tendsto_congr' hg').2 hgamma) hgp'
      ((tendsto_congr' hk').2 hkappaLimit)
  let g : ℕ → ℝ := fun n => gamma (epsilon n) (delta n)
  let eta : ℕ → ℝ := fun n => r n * g n
  have heta_pos : ∀ n : ℕ, 0 < n → 0 ≤ eta n := by
    intro n hn
    have he : 1 ≤ Real.exp (epsilon n) := by
      simpa using Real.exp_le_exp.mpr (hprivacy n hn).1
    exact mul_nonneg (hr n) (add_nonneg (sub_nonneg.mpr he) (hprivacy n hn).2.1)
  have hcal : ∀ n : ℕ, 0 < n → Real.exp (kappa * eta n) ≤ Real.exp (epsilon n) ∧
      (1 - kappa) * phi kappa (eta n) ≤ delta n := by
    intro n hn
    have hh := hr_cal n
    change Real.exp (kappa * (r n * gamma (e' n) (d' n))) ≤ Real.exp (e' n) ∧
      (1 - kappa) * phi kappa (r n * gamma (e' n) (d' n)) ≤ d' n at hh
    simpa [eta, g, e', d', hn] using hh
  let s : ℕ → ℝ := sigma epsilon delta
  have hlamR : 0 < lam.toReal := ENNReal.toReal_pos hlam_pos.ne' hlam_finite.ne
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hu := (tendsto_inv_atTop_zero.comp hnR).add
      ((tendsto_inv_atTop_zero.comp htau).pow 2)
    have hv := Real.continuous_sqrt.continuousAt.tendsto.comp hu
    simpa [s, sigma, inv_pow, Function.comp_def] using hv
  have hs_pos : ∀ n : ℕ, 0 < n → 0 < s n := by
    intro n hn
    change 0 < √((n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹)
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  have hnG : Tendsto (fun n : ℕ => (n : ℝ) * g n ^ 2) atTop (𝓝 lam.toReal) := by
    convert (ENNReal.tendsto_toReal hlam_finite.ne).comp hlambdaLimit using 1
    funext n
    exact (ENNReal.toReal_ofReal (show 0 ≤ (n : ℝ) * g n ^ 2 by positivity)).symm
  have hnoise : Tendsto (fun n : ℕ => √(n : ℝ) * eta n) atTop (𝓝 (√lam.toReal)) := by
    have hh : Tendsto (fun n : ℕ => r n * √((n : ℝ) * g n ^ 2)) atTop
        (𝓝 (1 * √lam.toReal)) := hr_lim.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hnG)
    rw [one_mul] at hh
    apply (tendsto_congr' _).2 hh
    filter_upwards [hgamma_pos] with n hn
    change 0 < g n at hn
    rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ)), Real.sqrt_sq_eq_abs, abs_of_pos hn]
    dsimp [eta]
    ring
  have hdrift : Tendsto (fun n : ℕ => (n : ℝ) * eta n * s n) atTop
      (𝓝 (√(1 + lam.toReal))) := by
    have hh : Tendsto (fun n : ℕ => r n * √(1 + (n : ℝ) * g n ^ 2)) atTop
        (𝓝 (1 * √(1 + lam.toReal))) :=
      hr_lim.mul (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hnG))
    rw [one_mul] at hh
    apply (tendsto_congr' _).2 hh
    filter_upwards [hgamma_pos, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    change 0 < g n at hn
    have hnR' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hng : 0 < (n : ℝ) * g n := mul_pos hnR' hn
    have hh' : ((n : ℝ) * g n) * s n = √(1 + (n : ℝ) * g n ^ 2) := by
      apply (sq_eq_sq₀ (mul_nonneg hng.le (hs_pos n hn0).le) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ((n : ℝ) * g n) ^ 2 * (√((n : ℝ)⁻¹ + (((n : ℝ) * g n) ^ 2)⁻¹)) ^ 2 = _
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    calc
      (n : ℝ) * eta n * s n = r n * (((n : ℝ) * g n) * s n) := by dsimp [eta]; ring
      _ = _ := by rw [hh']
  let point : ℕ → Vec p → Vec p := fun n h => theta0 + s n • h
  let target : ℕ → Vec p → Vec m := fun n h => (s n)⁻¹ • (psi (point n h) - psi theta0)
  have hlocal : ∀ (u : ℕ → Vec p) (h : Vec p), Tendsto u atTop (𝓝 h) →
      Tendsto (fun n => point n (u n)) atTop (nhdsWithin theta0 Theta) := by
    intro u h hu
    have hp : Tendsto (fun n => point n (u n)) atTop (𝓝 theta0) := by
      simpa [point] using tendsto_const_nhds.add (hs0.smul hu)
    exact tendsto_nhdsWithin_iff.mpr ⟨hp, hp.eventually (hopen.mem_nhds hzero)⟩
  have hdivide : ∀ {d : ℕ} (u : ℕ → Vec p) (h : Vec p), Tendsto u atTop (𝓝 h) →
      ∀ E : ℕ → Vec d,
        (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ‖E n‖ ≤ c * ‖s n • u n‖) →
        Tendsto (fun n => (s n)⁻¹ • E n) atTop (𝓝 0) := by
    intro d u h hu E hE
    have hbound : ∀ᶠ n in atTop, ‖u n‖ ≤ ‖h‖ + 1 := by
      have hh := hu.eventually (eventually_norm_sub_lt h zero_lt_one)
      filter_upwards [hh] with n hn
      have ht := norm_add_le (u n - h) h
      rw [sub_add_cancel] at ht
      linarith
    apply Metric.tendsto_atTop.mpr
    intro e he
    have hc : 0 < e / (2 * (‖h‖ + 1)) := by positivity
    have hh : ∀ᶠ n in atTop, dist ((s n)⁻¹ • E n) 0 < e := by
      filter_upwards [hE _ hc, hbound, eventually_gt_atTop (0 : ℕ)] with n hn hb hn0
      have hs := hs_pos n hn0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hn
      calc
        (s n)⁻¹ * ‖E n‖ ≤ (s n)⁻¹ * ((e / (2 * (‖h‖ + 1))) * (s n * ‖u n‖)) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ = (e / (2 * (‖h‖ + 1))) * ‖u n‖ := by field_simp
        _ ≤ (e / (2 * (‖h‖ + 1))) * (‖h‖ + 1) := mul_le_mul_of_nonneg_left hb hc.le
        _ = e / 2 := by field_simp
        _ < e := by linarith
    exact eventually_atTop.mp hh
  have htarget : ∀ (u : ℕ → Vec p) (h : Vec p), Tendsto u atTop (𝓝 h) →
      Tendsto (fun n => target n (u n)) atTop (𝓝 (J h)) := by
    intro u h hu
    let E : ℕ → Vec m := fun n => psi (point n (u n)) - psi theta0 - J (s n • u n)
    have hlin : Asymptotics.IsLittleO (nhdsWithin theta0 Theta)
        (fun x => psi x - psi theta0 - J (x - theta0)) (fun x => x - theta0) := by
      first | exact hJ.isLittleO | exact hJ.isLittleOTVS.isLittleO | exact hJ
    have hE : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ‖E n‖ ≤ c * ‖s n • u n‖ := by
      intro c hc
      simpa [E, point] using (hlocal u h hu).eventually (hlin.def hc)
    have hh := (hdivide u h hu E hE).add (J.continuous.continuousAt.tendsto.comp hu)
    rw [zero_add] at hh
    apply (tendsto_congr' _).2 hh
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs := (hs_pos n hn).ne'
    change (s n)⁻¹ • (psi (point n (u n)) - psi theta0) = (s n)⁻¹ • E n + J (u n)
    simp [E, smul_sub, smul_smul, hs]
  classical
  have hd_int : ∀ (theta : Vec p), theta ∈ Theta → ∀ (A : Set X), MeasurableSet A →
      (P theta : Measure X).real A = ∫ x in A, density theta x ∂mu := by
    intro theta ht A hA
    obtain ⟨hmeas, hnn, heq⟩ := hdensity theta ht
    rw [← integral_indicator hA]
    calc
      (P theta : Measure X).real A = ∫ x, A.indicator (fun _ : X => (1 : ℝ)) x ∂(P theta : Measure X) := by
        rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [heq, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
          (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
        apply integral_congr_ae
        filter_upwards [hnn] with x hx
        rw [ENNReal.toReal_ofReal hx]
        by_cases hxA : x ∈ A <;> simp [hxA, smul_eq_mul]
  have hshift_int : ∀ (part : PositivePartition P0) (t : Vec p) (j : Fin part.size),
      cellShift part score t j = ∫ x in part.label ⁻¹' {j}, scoreEval score t x * density theta0 x ∂mu := by
    intro part t j
    let A : Set X := part.label ⁻¹' {j}
    have hA : MeasurableSet A := part.measurable_label (MeasurableSet.singleton j)
    obtain ⟨hmeas, hnn, heq⟩ := hdensity theta0 hzero
    change (∫ x in A, scoreEval score t x ∂(P theta0 : Measure X)) = _
    rw [← integral_indicator hA, heq, integral_withDensity_eq_integral_toReal_smul
      hmeas.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hnn] with x hx
    rw [ENNReal.toReal_ofReal hx]
    by_cases hxA : x ∈ A <;> simp [hxA, smul_eq_mul, mul_comm]
  have hscore_smul : ∀ (c : ℝ) (h : Vec p) (x : X),
      scoreEval score (c • h) x = c * scoreEval score h x := by
    intro c h x
    unfold scoreEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (c * h j) * score x j = _
    ring
  have hcell_smul : ∀ (part : PositivePartition P0) (c : ℝ) (h : Vec p) (j : Fin part.size),
      cellShift part score (c • h) j = c * cellShift part score h j := by
    intro part c h j
    unfold cellShift
    simp only [hscore_smul]
    exact integral_smul c (scoreEval score h)
  have hcell_cont : ∀ (part : PositivePartition P0) (j : Fin part.size),
      Continuous (fun h : Vec p => cellShift part score h j) := by
    intro part j
    let e : Fin p → Vec p := fun i => WithLp.toLp 2 (fun l => if l = i then 1 else 0)
    have he : ∀ i : Fin p, scoreEval score (e i) = fun x => score x i := by
      intro i
      funext x
      simp [scoreEval, e, Finset.sum_ite_eq']
    have hf : (fun h : Vec p => cellShift part score h j) =
        fun h => ∑ i : Fin p, h i * (∫ x in part.label ⁻¹' {j}, score x i ∂P0) := by
      funext h
      unfold cellShift scoreEval
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i hi
        exact integral_smul (h i) (fun x => score x i)
      · intro i hi
        have hi' := (hcenter (e i)).1
        rw [he i] at hi'
        exact (hi'.const_mul (h i)).integrableOn
    rw [hf]
    fun_prop
  have hcat : ∀ (part : PositivePartition P0) (j : Fin part.size) (u : ℕ → Vec p) (h : Vec p),
      Tendsto u atTop (𝓝 h) →
      Tendsto (fun n => (s n)⁻¹ * ((P (point n (u n)) : Measure X).real (part.label ⁻¹' {j}) -
        cellProb part j)) atTop (𝓝 (cellShift part score h j)) := by
    intro part j u h hu
    let A : Set X := part.label ⁻¹' {j}
    have hA : MeasurableSet A := part.measurable_label (MeasurableSet.singleton j)
    let t : ℕ → Vec p := fun n => s n • u n
    have hmem := (tendsto_nhdsWithin_iff.mp (hlocal u h hu)).2
    have ht : Tendsto t atTop (nhdsWithin (0 : Vec p) {v | theta0 + v ∈ Theta}) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hmem⟩
      simpa using hs0.smul hu
    let err : ℕ → X → ℝ := fun n x => density (point n (u n)) x - density theta0 x -
      scoreEval score (t n) x * density theta0 x
    let E : ℕ → Vec 1 := fun n => WithLp.toLp 2 (fun _ => ∫ x in A, err n x ∂mu)
    have hEnorm : ∀ n, ‖E n‖ = |∫ x in A, err n x ∂mu| := by
      intro n
      simp [E, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hE : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ‖E n‖ ≤ c * ‖s n • u n‖ := by
      intro c hc
      filter_upwards [ht.eventually (hL1.def hc), hmem] with n hn hnmem
      have hi : Integrable (err n) mu := ((hint _ hnmem).sub (hint _ hzero)).sub (htan (t n))
      rw [hEnorm]
      calc
        |∫ x in A, err n x ∂mu| ≤ ∫ x in A, ‖err n x‖ ∂mu := by
          simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := mu.restrict A) (err n))
        _ ≤ ∫ x, ‖err n x‖ ∂mu := setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        _ ≤ c * ‖s n • u n‖ := le_trans (le_abs_self _) hn
    have hElim := (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).continuousAt.tendsto.comp
      (hdivide u h hu E hE)
    have hsum : Tendsto (fun n => (s n)⁻¹ * (∫ x in A, err n x ∂mu) +
        cellShift part score (u n) j) atTop (𝓝 (cellShift part score h j)) := by
      change Tendsto (fun n => (s n)⁻¹ * (∫ x in A, err n x ∂mu)) atTop (𝓝 (0 : ℝ)) at hElim
      simpa only [zero_add] using hElim.add ((hcell_cont part j).continuousAt.tendsto.comp hu)
    apply (tendsto_congr' _).2 hsum
    filter_upwards [hmem, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hi := hint _ hn
    have hi0 := hint _ hzero
    have hiT := htan (t n)
    change (s n)⁻¹ * ((P (point n (u n)) : Measure X).real A - (P theta0 : Measure X).real A) =
      (s n)⁻¹ * (∫ x in A, err n x ∂mu) + cellShift part score (u n) j
    rw [hd_int _ hn A hA, hd_int _ hzero A hA]
    have hexp : (∫ x in A, err n x ∂mu) = (∫ x in A, density (point n (u n)) x ∂mu) -
        (∫ x in A, density theta0 x ∂mu) - s n * cellShift part score (u n) j := by
      change (∫ x in A, (density (point n (u n)) - density theta0) x -
        scoreEval score (t n) x * density theta0 x ∂mu) = _
      rw [integral_sub (hi.sub hi0).integrableOn hiT.integrableOn]
      change (∫ x in A, density (point n (u n)) x - density theta0 x ∂mu) -
        (∫ x in A, scoreEval score (t n) x * density theta0 x ∂mu) = _
      rw [integral_sub hi.integrableOn hi0.integrableOn]
      change (∫ x in A, density (point n (u n)) x ∂mu) -
        (∫ x in A, density theta0 x ∂mu) -
        (∫ x in part.label ⁻¹' {j}, scoreEval score (t n) x * density theta0 x ∂mu) = _
      rw [← hshift_int part (t n) j]
      exact congrArg (fun y : ℝ => (∫ x in A, density (point n (u n)) x ∂mu) -
        (∫ x in A, density theta0 x ∂mu) - y) (hcell_smul part (s n) (u n) j)
    rw [hexp]
    have hs := (hs_pos n hn0).ne'
    field_simp
    <;> ring
  have hcell_sum : ∀ (part : PositivePartition P0),
      (∑ j : Fin part.size, cellProb part j) = 1 := by
    intro part
    let A : Fin part.size → Set X := fun j => part.label ⁻¹' {j}
    have hA : ∀ j, MeasurableSet (A j) := fun j => part.measurable_label (MeasurableSet.singleton j)
    have hcover : (⋃ j, A j) = Set.univ := by
      ext x
      simp [A]
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      exact hij ((show part.label x = i from hx).symm.trans (show part.label x = j from hy))
    have hi : IntegrableOn (fun _ : X => (1 : ℝ)) (⋃ j, A j) P0 := by
      apply Integrable.integrableOn
      exact integrable_const _
    have h := integral_iUnion hA hdisj hi
    rw [hcover, tsum_fintype] at h
    simpa [setIntegral_const, cellProb, A, P0] using h.symm
  have hcell_center : ∀ (part : PositivePartition P0) (u : Vec p),
      (∑ j : Fin part.size, cellShift part score u j) = 0 := by
    intro part u
    let A : Fin part.size → Set X := fun j => part.label ⁻¹' {j}
    have hA : ∀ j, MeasurableSet (A j) := fun j => part.measurable_label (MeasurableSet.singleton j)
    have hcover : (⋃ j, A j) = Set.univ := by
      ext x
      simp [A]
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      exact hij ((show part.label x = i from hx).symm.trans (show part.label x = j from hy))
    have hi : Integrable (scoreEval score u) P0 := (hcenter u).1
    have h := integral_iUnion hA hdisj hi.integrableOn
    rw [hcover, tsum_fintype] at h
    exact h.symm.trans (by simpa only [Measure.restrict_univ] using (hcenter u).2)
  have hGaussian_limit : ∀ (part : PositivePartition P0) (u : ℕ → Vec p) (h : Vec p),
      Tendsto u atTop (𝓝 h) →
      ∀ (V : (n : ℕ) → (Fin n → Fin part.size) → CountSpace part.size),
        (∀ n x j, (V n x).val j = eta n *
          (((Finset.univ.filter (fun i : Fin n => x i = j)).card : ℝ) - (n : ℝ) * cellProb part j)) →
        ∀ f : BoundedContinuousFunction (CountSpace part.size) ℝ,
        Tendsto (fun n : ℕ => ∫ x, f (V n (fun i => part.label (x i)))
          ∂(Measure.pi (fun _ : Fin n => (P (point n (u n)) : Measure X))))
          atTop (𝓝 (∫ v, f v ∂(gaussianCount part score lam.toReal h))) := by
    intro part u h hu V hV f
    let L : ℕ → ProbabilityMeasure (Fin part.size) := fun n =>
      (P (point n (u n))).map part.measurable_label.aemeasurable
    have hL : ∀ n (j : Fin part.size), (L n : Measure (Fin part.size)).real {j} =
        (P (point n (u n)) : Measure X).real (part.label ⁻¹' {j}) := by
      intro n j
      change ((Measure.map part.label (P (point n (u n)) : Measure X)) {j}).toReal = _
      rw [Measure.map_apply part.measurable_label (MeasurableSet.singleton j)]
      rfl
    let b : CountSpace part.size := ⟨fun j => √(1 + lam.toReal) * cellShift part score h j, by
      rw [← Finset.mul_sum, hcell_center, mul_zero]⟩
    have hrow : ∀ j, Tendsto (fun n => (L n : Measure (Fin part.size)).real {j}) atTop
        (𝓝 (cellProb part j)) := by
      intro j
      have hh := (hs0.mul (hcat part j u h hu)).add
        (tendsto_const_nhds (x := cellProb part j))
      rw [zero_mul, zero_add] at hh
      apply (tendsto_congr' _).2 hh
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [hL]
      have hsn := (hs_pos n hn).ne'
      field_simp
      <;> ring
    have hshift : ∀ j, Tendsto (fun n : ℕ => (n : ℝ) * eta n *
        ((L n : Measure (Fin part.size)).real {j} - cellProb part j)) atTop (𝓝 (b.val j)) := by
      intro j
      have hh := hdrift.mul (hcat part j u h hu)
      apply (tendsto_congr' _).2 hh
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [hL]
      have hsn := (hs_pos n hn).ne'
      field_simp
      <;> ring
    have hh := triangular_multinomial_count_limit_7c557015 (cellProb part) part.positive
      (hcell_sum part) L hrow eta lam.toReal hlamR b hnoise hshift V hV f
    apply (tendsto_congr' _).2 hh
    apply Filter.Eventually.of_forall
    intro n
    have hmap : Measure.map (fun x : Fin n → X => fun i => part.label (x i))
        (Measure.pi (fun _ : Fin n => (P (point n (u n)) : Measure X))) =
        Measure.pi (fun _ : Fin n => (L n : Measure (Fin part.size))) :=
      Measure.pi_map_pi (fun _ => part.measurable_label.aemeasurable)
    dsimp only
    rw [← hmap]
    have hm : Measurable (fun x : Fin n → X => fun i => part.label (x i)) := by
      have hl := part.measurable_label
      fun_prop
    exact (integral_map hm.aemeasurable
      (Measurable.of_discrete : Measurable (fun y => f (V n y))).aestronglyMeasurable).symm
  let C (k n : ℕ) (x : Fin n → Fin k) (j : Fin k) : ℕ :=
    (Finset.univ.filter (fun i : Fin n => x i = j)).card
  have hCsum : ∀ (k n : ℕ) (x : Fin n → Fin k), (∑ j, C k n x j) = n := by
    intro k n x
    simp only [C, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
  have hCmeas : ∀ (Q : PositivePartition P0) (n : ℕ),
      Measurable (counts Q : (Fin n → X) → Fin Q.size → ℕ) := by
    intro Q n
    have hl := Q.measurable_label
    have hm : Measurable (fun x : Fin n → X => fun i => Q.label (x i)) := by fun_prop
    exact (Measurable.of_discrete : Measurable (C Q.size n)).comp hm
  have hCdist : ∀ (Q : PositivePartition P0) (n : ℕ) (x y : Fin n → X), Adjacent x y →
      (∑ j : Fin Q.size, |(counts Q x j : ℝ) - (counts Q y j : ℝ)|) ≤ 2 := by
    intro Q n x y hxy
    by_cases he : x = y
    · simp [he]
    have hh : ∃ i : Fin n, x i ≠ y i := by
      by_contra! hn
      exact he (funext hn)
    obtain ⟨i, hi⟩ := hh
    have heq : ∀ j : Fin Q.size, (counts Q x j : ℝ) - (counts Q y j : ℝ) =
        (if Q.label (x i) = j then 1 else 0) - (if Q.label (y i) = j then 1 else 0) := by
      intro j
      simp only [counts, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← Finset.sum_erase_add Finset.univ (fun l : Fin n => if Q.label (x l) = j then (1 : ℝ) else 0) (Finset.mem_univ i),
        ← Finset.sum_erase_add Finset.univ (fun l : Fin n => if Q.label (y l) = j then (1 : ℝ) else 0) (Finset.mem_univ i)]
      have he' : (∑ l ∈ Finset.univ.erase i, if Q.label (x l) = j then (1 : ℝ) else 0) =
          ∑ l ∈ Finset.univ.erase i, if Q.label (y l) = j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        have hne := (Finset.mem_erase.mp hl).1
        have hl' : x l = y l := by
          by_contra hl'
          exact hne (hxy l i hl' hi)
        rw [hl']
      rw [he']
      ring
    simp only [heq]
    calc
      _ ≤ ∑ j : Fin Q.size, ((if Q.label (x i) = j then (1 : ℝ) else 0) +
          (if Q.label (y i) = j then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs <;> norm_num
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp only [eq_comm (a := Q.label (x i)), eq_comm (a := Q.label (y i)),
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num
  have hphi_mono : Monotone (phi kappa) := by
    intro x y hxy
    by_cases hk : kappa = 0
    · simpa [phi, hk]
    · simp only [phi, hk, if_false]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_monotone (mul_le_mul_of_nonneg_left hxy hkappa.1)) _) hkappa.1
  let A (Q : PositivePartition P0) (n : ℕ) (c : Fin Q.size → ℕ) : CountSpace Q.size :=
    if hc : (∑ j, c j) = n then
      ⟨fun j => eta n * ((c j : ℝ) - (n : ℝ) * cellProb Q j), by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hcell_sum, mul_one]
        have hcast : (∑ j : Fin Q.size, (c j : ℝ)) = (n : ℝ) := by exact_mod_cast hc
        rw [hcast, sub_self, mul_zero]⟩
    else ⟨0, by simp⟩
  have hAcoord : ∀ (Q : PositivePartition P0) n (x : Fin n → Fin Q.size) j,
      (A Q n (C Q.size n x)).val j = eta n * ((C Q.size n x j : ℝ) - (n : ℝ) * cellProb Q j) := by
    intro Q n x j
    simp [A, hCsum]
  have hAdist : ∀ (Q : PositivePartition P0) (n : ℕ), 0 < n → ∀ (x y : Fin n → X), Adjacent x y →
      countDist (A Q n (counts Q x)) (A Q n (counts Q y)) ≤ eta n := by
    intro Q n hn x y hxy
    have hcoord (x : Fin n → X) (j : Fin Q.size) :
        (A Q n (counts Q x)).val j = eta n * ((counts Q x j : ℝ) - (n : ℝ) * cellProb Q j) :=
      hAcoord Q n (fun i => Q.label (x i)) j
    have hterm (j : Fin Q.size) : |(A Q n (counts Q x)).val j - (A Q n (counts Q y)).val j| =
        eta n * |(counts Q x j : ℝ) - (counts Q y j : ℝ)| := by
      rw [hcoord, hcoord, ← mul_sub]
      rw [show (counts Q x j : ℝ) - (n : ℝ) * cellProb Q j -
        ((counts Q y j : ℝ) - (n : ℝ) * cellProb Q j) = (counts Q x j : ℝ) - (counts Q y j : ℝ) by ring]
      rw [abs_mul, abs_of_nonneg (heta_pos n hn)]
    unfold countDist
    simp only [hterm, ← Finset.mul_sum]
    have hle := mul_le_mul_of_nonneg_left (hCdist Q n x y hxy) (heta_pos n hn)
    linarith
  let release (n : ℕ) (z : Vec m) : Vec m := psi theta0 + s n • z
  have hmrel : ∀ n, Measurable (release n) := by intro n; dsimp [release]; fun_prop
  let hist (Q : PositivePartition P0) (K : Kernel (CountSpace Q.size) (Vec m)) (n : ℕ) :
      Kernel (Fin Q.size → ℕ) (Vec m) :=
    (K.map (release n)).comap (A Q n) Measurable.of_discrete
  let mech (Q : PositivePartition P0) (K : Kernel (CountSpace Q.size) (Vec m)) (n : ℕ) :
      Kernel (Fin n → X) (Vec m) := (hist Q K n).comap (counts Q) (hCmeas Q n)
  have hmech : ∀ (Q : PositivePartition P0) (K : Kernel (CountSpace Q.size) (Vec m)),
      profilePrivate kappa K → ∀ n, 0 < n → Private (epsilon n) (delta n) (mech Q K n) ∧
        UsesCounts Q (mech Q K n) := by
    intro Q K hK n hn
    letI : IsMarkovKernel K := hK.1
    letI : IsMarkovKernel (K.map (release n)) := Kernel.IsMarkovKernel.map K (hmrel n)
    letI : IsMarkovKernel (hist Q K n) := Kernel.IsMarkovKernel.comap _ Measurable.of_discrete
    letI : IsMarkovKernel (mech Q K n) := Kernel.IsMarkovKernel.comap _ (hCmeas Q n)
    refine ⟨⟨inferInstance, ?_⟩, ⟨hist Q K n, inferInstance, ?_⟩⟩
    · intro x y B hxy hB
      simp only [mech, hist, Kernel.comap_apply, Kernel.map_apply _ (hmrel n), Measure.map_apply (hmrel n) hB]
      have hh := hK.2 (A Q n (counts Q x)) (A Q n (counts Q y)) (release n ⁻¹' B) (hmrel n hB)
      have hd := hAdist Q n hn x y hxy
      have he := (Real.exp_monotone (mul_le_mul_of_nonneg_left hd hkappa.1)).trans (hcal n hn).1
      have hp := (mul_le_mul_of_nonneg_left (hphi_mono hd) (sub_nonneg.mpr hkappa.2)).trans (hcal n hn).2
      exact hh.trans (add_le_add (mul_le_mul_right' (ENNReal.ofReal_le_ofReal he) _) (ENNReal.ofReal_le_ofReal hp))
    · intro x
      exact Kernel.comap_apply _ _ _
  let quad (z t : Vec m) : ℝ := ∑ i : Fin m, (z i - t i) * ∑ j : Fin m, W i j * (z j - t j)
  have hquad_nn : ∀ z t, 0 ≤ quad z t := by
    intro z t
    simpa [quad, dotProduct, Matrix.mulVec] using
      hW.posSemidef.dotProduct_mulVec_nonneg (fun j => z j - t j)
  have hquad_cont : Continuous (fun zt : Vec m × Vec m => quad zt.1 zt.2) := by
    unfold quad
    fun_prop
  have hloss_meas : ∀ t, Measurable (fun z => loss W z t) := by
    intro t
    exact (hquad_cont.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have hrescale : ∀ n : ℕ, 0 < n → ∀ (h : Vec p) (z : Vec m),
      ENNReal.ofReal ((s n ^ 2)⁻¹) * loss W (release n z) (psi (point n h)) =
        loss W z (target n h) := by
    intro n hn h z
    have hs := (hs_pos n hn).ne'
    have hcoord (i : Fin m) : release n z i - psi (point n h) i =
        s n * (z i - target n h i) := by
      change psi theta0 i + s n * z i - psi (point n h) i =
        s n * (z i - (s n)⁻¹ * (psi (point n h) i - psi theta0 i))
      field_simp
      <;> ring
    have he : quad (release n z) (psi (point n h)) = s n ^ 2 * quad z (target n h) := by
      simp only [quad, hcoord, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    change ENNReal.ofReal ((s n ^ 2)⁻¹) * ENNReal.ofReal (quad (release n z) (psi (point n h))) = _
    rw [← ENNReal.ofReal_mul (by positivity), he]
    congr 1
    change (s n ^ 2)⁻¹ * (s n ^ 2 * quad z (target n h)) = quad z (target n h)
    field_simp
  have hrisk : ∀ (Q : PositivePartition P0) (K : Kernel (CountSpace Q.size) (Vec m))
      (n : ℕ), 0 < n → ∀ h : Vec p,
      ENNReal.ofReal ((s n ^ 2)⁻¹) * risk P psi W (mech Q K n) (point n h) =
        ∫⁻ x : Fin n → X, ∫⁻ z, loss W z (target n h) ∂(K (A Q n (counts Q x)))
          ∂(Measure.pi (fun _ : Fin n => (P (point n h) : Measure X))) := by
    intro Q K n hn h
    rw [risk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [mech, hist, Kernel.comap_apply, Kernel.map_apply _ (hmrel n)]
    rw [lintegral_map (hloss_meas _) (hmrel n), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    exact hrescale n hn h
  have hGprob : ∀ (Q : PositivePartition P0) (h : Vec p),
      IsProbabilityMeasure (gaussianCount Q score lam.toReal h) := by
    intro Q h
    let gμ : Measure (Fin Q.size → ℝ) := Measure.pi
      (fun j => gaussianReal 0 ⟨cellProb Q j, (Q.positive j).le⟩)
    let T : (Fin Q.size → ℝ) → Fin Q.size → ℝ := fun u j =>
      √(1 + lam.toReal) * cellShift Q score h j + √lam.toReal *
        (u j - cellProb Q j * ∑ i : Fin Q.size, u i)
    let S : Set (Fin Q.size → ℝ) := {v | ∑ j, v j = 0}
    have hS : MeasurableSet S := by
      change MeasurableSet {v : Fin Q.size → ℝ | (∑ j, v j) = 0}
      exact (show Continuous (fun v : Fin Q.size → ℝ => ∑ j, v j) by fun_prop).measurable
        (MeasurableSet.singleton (0 : ℝ))
    have hT : Measurable T := by dsimp [T]; fun_prop
    have hpre : T ⁻¹' S = Set.univ := by
      ext u
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      change (∑ j, T u j) = 0
      dsimp [T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcell_center,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hcell_sum]
      ring
    constructor
    change (Measure.comap (Subtype.val : CountSpace Q.size → _) (Measure.map T gμ)) Set.univ = 1
    have hEmb : MeasurableEmbedding (Subtype.val : CountSpace Q.size → Fin Q.size → ℝ) :=
      MeasurableEmbedding.subtype_coe hS
    rw [hEmb.comap_apply, Set.image_univ]
    have hrange : Set.range (Subtype.val : CountSpace Q.size → _) = S := by
      ext v
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    rw [hrange, Measure.map_apply hT hS, hpre]
    simp [gμ]
  let criterion (Q : PositivePartition P0) (K : Kernel (CountSpace Q.size) (Vec m)) : ℝ≥0∞ :=
    ⨆ h : H, ∫⁻ v, ∫⁻ z, loss W z (J h.val) ∂(K v) ∂(gaussianCount Q score lam.toReal h.val)
  let B : ℝ≥0∞ := ⨅ Q : PositivePartition P0, partitionBenchmark Q score J W kappa lam.toReal R
  let Q0 : PositivePartition P0 := ⟨1, fun _ => 0, measurable_const, by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [P0, Measure.real]⟩
  have hconst : ∀ Q : PositivePartition P0,
      profilePrivate kappa (Kernel.deterministic (fun _ : CountSpace Q.size => (0 : Vec m)) measurable_const) := by
    intro Q
    refine ⟨inferInstance, ?_⟩
    intro x y S hS
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
    have hd : 0 ≤ countDist x y := by unfold countDist; positivity
    have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (kappa * countDist x y)) := by
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_monotone (mul_nonneg hkappa.1 hd))
    calc
      _ = 1 * (Measure.dirac (0 : Vec m)) S := by rw [one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (kappa * countDist x y)) * (Measure.dirac (0 : Vec m)) S :=
        mul_le_mul_right' he _
      _ ≤ _ := by simp
  have hHne : H.Nonempty := by
    refine ⟨0, ?_⟩
    change qZero P0 score 0 ≤ R
    simpa [qZero, scoreEval] using hR.le
  have hBfinite : B < ⊤ := by
    obtain ⟨hmax, hhmax, hmaxim⟩ := hH.exists_isMaxOn hHne
      (hquad_cont.comp (continuous_const.prodMk J.continuous)).continuousOn
    let K0 : Kernel (CountSpace Q0.size) (Vec m) := Kernel.deterministic (fun _ => 0) measurable_const
    calc
      B ≤ partitionBenchmark Q0 score J W kappa lam.toReal R := iInf_le _ Q0
      _ ≤ criterion Q0 K0 := by
        change (⨅ K : {K : Kernel (CountSpace Q0.size) (Vec m) // profilePrivate kappa K},
          criterion Q0 K.val) ≤ criterion Q0 K0
        let k0 : {K : Kernel (CountSpace Q0.size) (Vec m) // profilePrivate kappa K} := ⟨K0, hconst Q0⟩
        exact iInf_le (fun k => criterion Q0 k.val) k0
      _ ≤ ENNReal.ofReal (quad 0 (J hmax)) := by
        apply iSup_le
        intro h
        letI := hGprob Q0 h.val
        have hle : quad 0 (J h.val) ≤ quad 0 (J hmax) := hmaxim h.property
        calc
          _ = loss W 0 (J h.val) := by
            simp only [K0, Kernel.deterministic_apply]
            rw [show (fun v : CountSpace Q0.size => ∫⁻ z, loss W z (J h.val) ∂(Measure.dirac (0 : Vec m))) =
              fun _ => loss W 0 (J h.val) from by
                funext v; exact lintegral_dirac' _ (hloss_meas _)]
            simp
          _ ≤ _ := ENNReal.ofReal_le_ofReal hle
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hthreshold : B < B + ENNReal.ofReal a :=
    ENNReal.lt_add_right hBfinite.ne (ENNReal.ofReal_pos.mpr ha).ne'
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.mp hthreshold
  change (⨅ K : {K : Kernel (CountSpace Q.size) (Vec m) // profilePrivate kappa K},
    criterion Q K.val) < B + ENNReal.ofReal a at hQ
  obtain ⟨K, hKloss⟩ := iInf_lt_iff.mp hQ
  let energy (z : Vec m) : ℝ := quad z 0
  have henergy_cont : Continuous energy := hquad_cont.comp (continuous_id.prodMk continuous_const)
  have henergy_pos : ∀ z : Vec m, z ≠ 0 → 0 < energy z := by
    intro z hz
    have hz' : (fun j : Fin m => z j) ≠ 0 := by
      intro hz'
      apply hz
      ext j
      exact congrFun hz' j
    simpa [energy, quad, dotProduct, Matrix.mulVec] using hW.dotProduct_mulVec_pos hz'
  have henergy_smul : ∀ (c : ℝ) (z : Vec m), energy (c • z) = c ^ 2 * energy z := by
    intro c z
    change (∑ i : Fin m, (c * z i - 0) * ∑ j : Fin m, W i j * (c * z j - 0)) = _
    simp only [energy, quad, sub_zero]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change (c * z i) * (W i j * (c * z j)) = c ^ 2 * ((z i - (0 : ℝ)) * (W i j * (z j - 0)))
    ring
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ z : Vec m, c * ‖z‖ ^ 2 ≤ energy z := by
    let S : Set (Vec m) := Metric.sphere 0 1
    by_cases hS : S.Nonempty
    · obtain ⟨z0, hz0, hzmin⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMinOn hS henergy_cont.continuousOn
      have hz0' : z0 ≠ 0 := by
        intro he
        have hh : dist z0 0 = 1 := hz0
        simp [he] at hh
      refine ⟨energy z0, henergy_pos _ hz0', ?_⟩
      intro z
      by_cases hz : z = 0
      · simpa [hz] using hquad_nn 0 0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hzS : ‖z‖⁻¹ • z ∈ S := by
        change dist (‖z‖⁻¹ • z) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
      have he := hzmin hzS
      change energy z0 ≤ energy (‖z‖⁻¹ • z) at he
      rw [henergy_smul] at he
      have hh := mul_le_mul_of_nonneg_right he (sq_nonneg ‖z‖)
      convert hh using 1
      field_simp
    · refine ⟨1, zero_lt_one, ?_⟩
      intro z
      have hz : z = 0 := by
        by_contra hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        apply hS
        refine ⟨‖z‖⁻¹ • z, ?_⟩
        change dist (‖z‖⁻¹ • z) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
      simpa [hz] using hquad_nn 0 0
  have hquad_gap : ∀ z t : Vec m, energy z ≤ 2 * quad z t + 2 * quad 0 t := by
    intro z t
    have h : 2 * quad z t + 2 * quad 0 t = energy z + energy (z - (2 : ℝ) • t) := by
      simp only [quad, energy, sub_zero, zero_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change 2 * ((z i - t i) * (W i j * (z j - t j))) +
        2 * (((0 : ℝ) - t i) * (W i j * (0 - t j))) =
        (z i - 0) * (W i j * (z j - 0)) +
          ((z i - 2 * t i) - 0) * (W i j * ((z j - 2 * t j) - 0))
      ring
    rw [h]
    exact le_add_of_nonneg_right (hquad_nn _ _)
  obtain ⟨c, hc, hco⟩ := hcoercive
  obtain ⟨hmax, hhmax, hmaxim⟩ := hH.exists_isMaxOn hHne
    (hquad_cont.comp (continuous_const.prodMk J.continuous)).continuousOn
  let D : ℝ := quad 0 (J hmax)
  have hD : 0 ≤ D := hquad_nn _ _
  let U : ℝ := 1 + 4 * D / c
  have hU : 0 < U := by dsimp [U]; positivity
  have hU' : 4 * D ≤ c * U ^ 2 := by
    have h1 : 1 ≤ U := le_add_of_nonneg_right (by positivity : 0 ≤ 4 * D / c)
    have h2 : 4 * D ≤ c * U := by dsimp [U]; field_simp; linarith
    nlinarith [mul_nonneg hc.le (mul_nonneg hU.le (sub_nonneg.mpr h1))]
  let clip (z : Vec m) : Vec m := if ‖z‖ ≤ U then z else 0
  have hmclip : Measurable clip := by
    exact measurable_id.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
  have hclip_bound : ∀ z : Vec m, ‖clip z‖ ≤ U := by
    intro z
    by_cases hz : ‖z‖ ≤ U <;> simp [clip, hz, hU.le]
  have hclip_loss : ∀ (h : H) (z : Vec m), loss W (clip z) (J h.val) ≤ loss W z (J h.val) := by
    intro h z
    by_cases hz : ‖z‖ ≤ U
    · simp [clip, hz]
    have hle : quad 0 (J h.val) ≤ D := hmaxim h.property
    have hz' : U ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [not_le.mp hz, hU.le]
    have he := (hU'.trans (mul_le_mul_of_nonneg_left hz' hc.le)).trans (hco z)
    have hg := hquad_gap z (J h.val)
    simp only [clip, if_neg hz, loss]
    apply ENNReal.ofReal_le_ofReal
    change quad 0 (J h.val) ≤ quad z (J h.val)
    linarith
  let Kb : Kernel (CountSpace Q.size) (Vec m) := K.val.map clip
  have hKb : profilePrivate kappa Kb := by
    letI : IsMarkovKernel K.val := K.property.1
    refine ⟨Kernel.IsMarkovKernel.map _ hmclip, ?_⟩
    intro v w S hS
    simp only [Kb, Kernel.map_apply _ hmclip, Measure.map_apply hmclip hS]
    exact K.property.2 v w (clip ⁻¹' S) (hmclip hS)
  have hKb_loss : criterion Q Kb ≤ criterion Q K.val := by
    apply iSup_le
    intro h
    apply le_trans _ (le_iSup (fun h : H => ∫⁻ v, ∫⁻ z, loss W z (J h.val) ∂(K.val v)
      ∂(gaussianCount Q score lam.toReal h.val)) h)
    apply lintegral_mono
    intro v
    simp only [Kb, Kernel.map_apply _ hmclip, lintegral_map (hloss_meas _) hmclip]
    exact lintegral_mono (hclip_loss h)
  letI : IsMarkovKernel Kb := hKb.1
  have hOutput : ∀ v : CountSpace Q.size, ∀ᵐ z ∂(Kb v), z ∈ Metric.closedBall (0 : Vec m) U := by
    intro v
    have hS : MeasurableSet (Metric.closedBall (0 : Vec m) U) := Metric.isClosed_closedBall.measurableSet
    rw [ae_iff]
    change (Kb v) (Metric.closedBall (0 : Vec m) U)ᶜ = 0
    simp only [Kb, Kernel.map_apply _ hmclip, Measure.map_apply hmclip hS.compl]
    have he : clip ⁻¹' (Metric.closedBall (0 : Vec m) U)ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hz (by simpa [Metric.mem_closedBall, dist_zero_right] using hclip_bound z)
    rw [he, measure_empty]
  have hPhi0 : Continuous (phi kappa) := by
    by_cases hk : kappa = 0
    · rw [hk]
      change Continuous (fun d : ℝ => if (0 : ℝ) = 0 then d else _)
      simpa only [if_true] using (continuous_id : Continuous (fun d : ℝ => d))
    · unfold phi
      simp only [hk, if_false]
      fun_prop
  have hdist0 : ∀ (v : CountSpace Q.size), Tendsto (fun w => countDist w v) (𝓝 v) (𝓝 0) := by
    intro v
    have hc : Continuous (fun w : CountSpace Q.size => countDist w v) := by
      let F : (Fin Q.size → ℝ) → ℝ := fun w => (1 / 2 : ℝ) * ∑ j, |w j - v.val j|
      have hF : Continuous F := by dsimp [F]; fun_prop
      exact hF.comp continuous_subtype_val
    have hh := hc.continuousAt (x := v).tendsto
    simpa [countDist] using hh
  have hdist_symm : ∀ (v w : CountSpace Q.size), countDist v w = countDist w v := by
    intro v w
    unfold countDist
    congr 1
    exact Finset.sum_congr rfl (fun j hj => abs_sub_comm _ _)
  let dErr (d : ℝ) : ℝ := Real.exp (kappa * d) - 1 + (1 - kappa) * phi kappa d
  have hdErr_cont : Continuous dErr := by dsimp [dErr]; fun_prop
  have hdErr_zero : dErr 0 = 0 := by simp [dErr, phi]
  have hset_bound : ∀ (v w : CountSpace Q.size) (S : Set (Vec m)), MeasurableSet S →
      |(Kb v).real S - (Kb w).real S| ≤ dErr (countDist v w) := by
    have hforward : ∀ (v w : CountSpace Q.size) (S : Set (Vec m)), MeasurableSet S →
        (Kb v).real S - (Kb w).real S ≤ dErr (countDist v w) := by
      intro v w S hS
      let d := countDist v w
      have hd : 0 ≤ d := by dsimp [d, countDist]; positivity
      have he : 1 ≤ Real.exp (kappa * d) := by
        simpa using Real.exp_monotone (mul_nonneg hkappa.1 hd)
      have hphi : 0 ≤ phi kappa d := by
        have h := hphi_mono hd
        simpa [phi] using h
      have hp : 0 ≤ (1 - kappa) * phi kappa d := mul_nonneg (sub_nonneg.mpr hkappa.2) hphi
      have hh := hKb.2 v w S hS
      change Kb v S ≤ ENNReal.ofReal (Real.exp (kappa * d)) * Kb w S +
        ENNReal.ofReal ((1 - kappa) * phi kappa d) at hh
      have hprod : ENNReal.ofReal (Real.exp (kappa * d)) * Kb w S ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Kb w) S)
      have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hprod, ENNReal.ofReal_ne_top⟩) hh
      rw [ENNReal.toReal_add hprod ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hp] at hh'
      have hb : (Kb w).real S ≤ 1 := measureReal_le_one
      change (Kb v).real S ≤ Real.exp (kappa * d) * (Kb w).real S + _ at hh'
      dsimp only [dErr]
      change (Kb v).real S - (Kb w).real S ≤ Real.exp (kappa * d) - 1 + _
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hb)]
    intro v w S hS
    apply abs_le.mpr
    have h1 := hforward v w S hS
    have h2 := hforward w v S hS
    rw [hdist_symm w v] at h2
    constructor <;> linarith
  have htest : ∀ (f : Vec m → ℝ) (M : ℝ), Measurable f → 0 ≤ M →
      (∀ z, 0 ≤ f z ∧ f z ≤ M) →
      Continuous (fun v : CountSpace Q.size => ∫ z, f z ∂(Kb v)) := by
    intro f M hf hM hfb
    let L (v : CountSpace Q.size) (t : ℝ) := (Kb v).real {z | t ≤ f z}
    have hL_int (v : CountSpace Q.size) : IntegrableOn (L v) (Set.Ioc 0 M) volume := by
      have hanti : Antitone (L v) := by
        intro t u htu
        exact measureReal_mono (fun z hz => htu.trans hz) (measure_ne_top (Kb v) _)
      letI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) M)) := by infer_instance
      exact Integrable.of_bound hanti.measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => by
          have hnn : 0 ≤ (Kb v).real {z | t ≤ f z} := ENNReal.toReal_nonneg
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L v t from hnn)]
          exact measureReal_le_one)
    have hlayer (v : CountSpace Q.size) : (∫ z, f z ∂(Kb v)) = ∫ t in Set.Ioc 0 M, L v t := by
      have hi := Integrable.of_bound (μ := Kb v) hf.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hfb z).1]; exact (hfb z).2)
      rw [hi.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun z => (hfb z).1)]
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi (fun t ht => ht.1)
      intro t ht
      have htM : M < t := lt_of_not_ge fun htM => ht.2 ⟨ht.1, htM⟩
      have he : {z | t ≤ f z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun z hz => (not_le_of_gt htM) ((show t ≤ f z from hz).trans (hfb z).2))
      simp [L, he]
    have hdiff (v w : CountSpace Q.size) :
        |(∫ z, f z ∂(Kb v)) - (∫ z, f z ∂(Kb w))| ≤ M * dErr (countDist v w) := by
      rw [hlayer v, hlayer w, ← integral_sub (hL_int v) (hL_int w)]
      have hL : ∀ t, |L v t - L w t| ≤ dErr (countDist v w) := fun t =>
        hset_bound v w _ (measurableSet_le measurable_const hf)
      calc
        _ ≤ ∫ t in Set.Ioc 0 M, |L v t - L w t| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc 0 M)) (fun t => L v t - L w t))
        _ ≤ ∫ _ in Set.Ioc 0 M, dErr (countDist v w) :=
          integral_mono ((hL_int v).sub (hL_int w)).norm (integrable_const _) hL
        _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hM]
    apply continuous_iff_continuousAt.mpr
    intro v
    change Tendsto _ (𝓝 v) (𝓝 _)
    have hlim : Tendsto (fun w => M * dErr (countDist w v)) (𝓝 v) (𝓝 0) := by
      have hu := hdErr_cont.continuousAt.tendsto.comp (hdist0 v)
      rw [hdErr_zero] at hu
      simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hu
    have hh : Tendsto (fun w => |(∫ z, f z ∂(Kb w)) - (∫ z, f z ∂(Kb v))|) (𝓝 v) (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun w => hdiff w v) hlim
    have hsub : Tendsto (fun w => (∫ z, f z ∂(Kb w)) - (∫ z, f z ∂(Kb v))) (𝓝 v) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := ∫ z, f z ∂(Kb v)))
  let Out : Set (Vec m) := Metric.closedBall 0 U
  have hOut : IsCompact Out := ProperSpace.isCompact_closedBall _ _
  have hOutmeas : MeasurableSet Out := hOut.isClosed.measurableSet
  have hOutne : Out.Nonempty := ⟨0, by simp [Out, Metric.mem_closedBall, hU.le]⟩
  let F (t : Vec m) (v : CountSpace Q.size) : ℝ := ∫ z, quad z t ∂(Kb v)
  have hF : ∀ t : Vec m, ∃ f : BoundedContinuousFunction (CountSpace Q.size) ℝ,
      ∀ v, f v = F t v := by
    intro t
    have hcont : Continuous (fun z => quad z t) := hquad_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨zmax, hzmax, hmax⟩ := hOut.exists_isMaxOn hOutne hcont.continuousOn
    let M := quad zmax t
    let q : Vec m → ℝ := Out.indicator (fun z => quad z t)
    have hq_meas : Measurable q := hcont.measurable.indicator hOutmeas
    have hq (z : Vec m) : 0 ≤ q z ∧ q z ≤ M := by
      by_cases hz : z ∈ Out
      · simpa [q, hz] using And.intro (hquad_nn z t) (show quad z t ≤ M from hmax hz)
      · simp [q, hz, M, hquad_nn]
    have heq (v : CountSpace Q.size) : (∫ z, q z ∂(Kb v)) = F t v := by
      apply integral_congr_ae
      filter_upwards [hOutput v] with z hz
      exact Set.indicator_of_mem hz _
    have hb (v : CountSpace Q.size) : 0 ≤ (∫ z, q z ∂(Kb v)) ∧ (∫ z, q z ∂(Kb v)) ≤ M := by
      refine ⟨integral_nonneg (fun z => (hq z).1), ?_⟩
      have hI : Integrable q (Kb v) := Integrable.of_bound hq_meas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hq z).1] using (hq z).2)
      have hh := integral_mono hI (integrable_const M) (fun z => (hq z).2)
      simpa using hh
    refine ⟨BoundedContinuousFunction.mkOfBound ⟨_, htest q M hq_meas (hquad_nn _ _) hq⟩ M ?_, heq⟩
    intro v w
    change dist (∫ z, q z ∂(Kb v)) (∫ z, q z ∂(Kb w)) ≤ M
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [(hb v).1, (hb w).2], by linarith only [(hb v).2, (hb w).1]⟩
  have hIquad : ∀ (t : Vec m) (v : CountSpace Q.size), Integrable (fun z => quad z t) (Kb v) := by
    intro t v
    have hh : Continuous (fun z => quad z t) := hquad_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨zmax, hzmax, hmax⟩ := hOut.exists_isMaxOn hOutne hh.continuousOn
    apply Integrable.of_bound hh.measurable.aestronglyMeasurable (quad zmax t)
    filter_upwards [hOutput v] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hquad_nn z t)]
    exact hmax hz
  have hFloss : ∀ (t : Vec m) (v : CountSpace Q.size),
      ENNReal.ofReal (F t v) = ∫⁻ z, loss W z t ∂(Kb v) := by
    intro t v
    exact ofReal_integral_eq_lintegral_ofReal (hIquad t v)
      (Filter.Eventually.of_forall fun z => hquad_nn z t)
  have hFnn : ∀ (t : Vec m) (v : CountSpace Q.size), 0 ≤ F t v :=
    fun t v => integral_nonneg fun z => hquad_nn z t
  have hF_uniform : ∀ (t : ℕ → Vec m) (b : Vec m), Tendsto t atTop (𝓝 b) →
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ v, |F (t n) v - F b v| ≤ e := by
    intro t b ht e he
    let B1 := Metric.closedBall b 1
    have huc := Metric.uniformContinuousOn_iff.mp
      ((hOut.prod (ProperSpace.isCompact_closedBall b 1)).uniformContinuousOn_of_continuous hquad_cont.continuousOn)
    obtain ⟨d, hd, hmod⟩ := huc e he
    have ht' := (tendsto_iff_dist_tendsto_zero.mp ht).eventually_lt_const (lt_min zero_lt_one hd)
    filter_upwards [ht'] with n hn v
    have hnear : dist (t n) b < d := hn.trans_le (min_le_right _ _)
    have hball : t n ∈ B1 := (hn.trans_le (min_le_left _ _)).le
    have hb : b ∈ B1 := by simp [B1, Metric.mem_closedBall]
    have hh : ∀ᵐ z ∂(Kb v), ‖quad z (t n) - quad z b‖ ≤ e := by
      filter_upwards [hOutput v] with z hz
      have hq := hmod (z, t n) ⟨hz, hball⟩ (z, b) ⟨hz, hb⟩ (by simpa only [dist_prod_same_left] using hnear)
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hq.le
    have hbnd := norm_integral_le_of_norm_le_const hh
    change |F (t n) v - F b v| ≤ e
    unfold F
    rw [← integral_sub (hIquad _ _) (hIquad _ _)]
    simpa [Real.norm_eq_abs] using hbnd
  let V (n : ℕ) (y : Fin n → Fin Q.size) := A Q n (C Q.size n y)
  let stat (n : ℕ) (x : Fin n → X) := V n (fun i => Q.label (x i))
  have hmstat : ∀ n, Measurable (stat n) := fun n =>
    (Measurable.of_discrete : Measurable (A Q n)).comp (hCmeas Q n)
  let G (h : Vec p) : ℝ≥0∞ :=
    ∫⁻ v, ∫⁻ z, loss W z (J h) ∂(Kb v) ∂(gaussianCount Q score lam.toReal h)
  let val (n : ℕ) (h : Vec p) : ℝ≥0∞ := ENNReal.ofReal ((s n ^ 2)⁻¹) *
    risk P psi W (mech Q Kb n) (point n h)
  have hval_lim : ∀ (u : ℕ → Vec p) (h : Vec p), Tendsto u atTop (𝓝 h) →
      Tendsto (fun n => val n (u n)) atTop (𝓝 (G h)) := by
    intro u h hu
    let μn (n : ℕ) := Measure.pi (fun _ : Fin n => (P (point n (u n)) : Measure X))
    let μg := gaussianCount Q score lam.toReal h
    letI : IsProbabilityMeasure μg := hGprob Q h
    obtain ⟨f, hf⟩ := hF (J h)
    have hlim : Tendsto (fun n => ∫ x, f (stat n x) ∂(μn n)) atTop (𝓝 (∫ v, f v ∂μg)) :=
      hGaussian_limit Q u h hu V (hAcoord Q) f
    let g (n : ℕ) (x : Fin n → X) := F (target n (u n)) (stat n x)
    have hg_int : ∀ n, Integrable (g n) (μn n) := by
      intro n
      obtain ⟨b, hb⟩ := hF (target n (u n))
      let b' : BoundedContinuousFunction (CountSpace Q.size) ℝ := b
      have hi := b'.integrable (Measure.map (stat n) (μn n))
      have he : g n = fun x => b' (stat n x) := funext fun x => (hb (stat n x)).symm
      rw [he]
      exact hi.comp_aemeasurable (hmstat n).aemeasurable
    have hf_int : ∀ n, Integrable (fun x => f (stat n x)) (μn n) := by
      intro n
      exact (f.integrable (Measure.map (stat n) (μn n))).comp_aemeasurable (hmstat n).aemeasurable
    have hdiff : Tendsto (fun n => (∫ x, g n x ∂(μn n)) - ∫ x, f (stat n x) ∂(μn n)) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro e he
      apply eventually_atTop.mp
      filter_upwards [hF_uniform _ _ (htarget u h hu) (e / 2) (by positivity)] with n hn
      rw [dist_zero_right, ← integral_sub (hg_int n) (hf_int n)]
      have hh : ∀ᵐ x ∂(μn n), ‖g n x - f (stat n x)‖ ≤ e / 2 :=
        Filter.Eventually.of_forall fun x => by simpa only [g, hf, Real.norm_eq_abs] using hn (stat n x)
      have hh' := norm_integral_le_of_norm_le_const hh
      have hb : ‖∫ x, g n x - f (stat n x) ∂(μn n)‖ ≤ e / 2 := by simpa [μn] using hh'
      exact hb.trans_lt (by linarith)
    have hreal : Tendsto (fun n => ∫ x, g n x ∂(μn n)) atTop (𝓝 (∫ v, f v ∂μg)) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add hlim
    have hG : G h = ENNReal.ofReal (∫ v, f v ∂μg) := by
      rw [ofReal_integral_eq_lintegral_ofReal (f.integrable μg)
        (Filter.Eventually.of_forall fun v => by rw [hf]; exact hFnn _ _)]
      apply lintegral_congr
      intro v
      rw [hf, hFloss]
    rw [hG]
    apply (tendsto_congr' _).2 (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change val n (u n) = ENNReal.ofReal (∫ x, g n x ∂(μn n))
    dsimp only [val]
    rw [hrisk Q Kb n hn, ofReal_integral_eq_lintegral_ofReal (hg_int n)
      (Filter.Eventually.of_forall fun x => hFnn _ _)]
    apply lintegral_congr
    intro x
    change (∫⁻ z, loss W z (target n (u n)) ∂(Kb (stat n x))) = _
    exact (hFloss _ _).symm
  have hsmall : ∀ᶠ n in atTop, ∀ h : H, val n h.val ≤ B + ENNReal.ofReal a := by
    by_contra hb
    have hf : ∃ᶠ n in atTop, ∃ h : H, B + ENNReal.ofReal a < val n h.val := by
      apply (not_eventually.mp hb).mono
      intro n hn
      by_contra! hc
      exact hn hc
    obtain ⟨ι, hι, hbad⟩ := extraction_of_frequently_atTop hf
    choose u hu using hbad
    obtain ⟨h, hh, φ, hφ, hlim⟩ := hH.tendsto_subseq (x := fun n => (u n).val) (fun n => (u n).property)
    let ix : ℕ → ℕ := ι ∘ φ
    have hix : StrictMono ix := hι.comp hφ
    let v : ℕ → Vec p := fun n => if hn : ∃ j, ix j = n then (u (φ (Classical.choose hn))).val else h
    have hv (j : ℕ) : v (ix j) = (u (φ j)).val := by
      have he : ∃ l, ix l = ix j := ⟨j, rfl⟩
      have hi : Classical.choose he = j := hix.injective (Classical.choose_spec he)
      simp only [v, dif_pos he, hi]
    have hvlim : Tendsto v atTop (𝓝 h) := by
      apply Metric.tendsto_atTop.mpr
      intro e he
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim e he
      refine ⟨ix N, ?_⟩
      intro n hn
      by_cases hmem : ∃ j, ix j = n
      · obtain ⟨j, rfl⟩ := hmem
        rw [hv]
        exact hN j (by by_contra! hj; exact (not_lt_of_ge hn) (hix hj))
      · simp [v, hmem, he]
    have hGbound : G h ≤ criterion Q Kb := le_iSup (fun h : H => G h.val) ⟨h, hh⟩
    have hlt : G h < B + ENNReal.ofReal a := (hGbound.trans hKb_loss).trans_lt hKloss
    have he := ((hval_lim v h hvlim).comp hix.tendsto_atTop).eventually_lt_const hlt
    obtain ⟨j, hj⟩ := he.exists
    change val (ix j) (v (ix j)) < B + ENNReal.ofReal a at hj
    rw [hv] at hj
    exact (not_lt_of_ge hj.le) (hu (φ j))
  refine ⟨Q, mech Q Kb, hmech Q Kb hKb, ?_⟩
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ≥0∞))
    (fun _ => zero_le _)) ?_
  filter_upwards [hsmall] with n hn
  change ENNReal.ofReal ((s n ^ 2)⁻¹) *
    (⨆ theta : {theta : Vec p // theta ∈ neighborhood theta0 (qZero P0 score) (s n) R},
      risk P psi W (mech Q Kb n) theta.val) ≤ B + ENNReal.ofReal a
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro theta
  obtain ⟨h, hh, he⟩ := theta.property
  change point n h = theta.val at he
  rw [← he]
  exact hn ⟨h, hh⟩
  /- @proof-region region.target-node.session.296fa8b76376b253 end -/

end Statlib.Imported

