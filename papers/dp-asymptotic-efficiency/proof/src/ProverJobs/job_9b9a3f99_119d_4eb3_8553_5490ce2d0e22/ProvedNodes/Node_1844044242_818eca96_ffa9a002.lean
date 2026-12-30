import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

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
theorem dqm_density_l1_remainder_818eca96 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score),
    ∀ b : ℝ, 0 < b →
      ∀ᶠ t in nhdsWithin (0 : Vec p) {t : Vec p | theta0 + t ∈ Theta},
        (∫⁻ x : X, ENNReal.ofReal
          (|density (theta0 + t) x - density theta0 x - scoreEval score t x * density theta0 x|) ∂mu) ≤
          ENNReal.ofReal (b * ‖t‖) := by
  /- @proof-region region.target-node.session.20057793eaaf1aa3 begin -/
  intro X _ p Theta theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm b hb
  let u (theta : Vec p) (x : X) := Real.sqrt (density theta x)
  have huM (theta : Vec p) (htheta : theta ∈ Theta) : Measurable (u theta) :=
    (hdensity theta htheta).1.sqrt
  have huSq (theta : Vec p) (htheta : theta ∈ Theta) :
      ∀ᵐ x ∂mu, u theta x ^ 2 = density theta x := by
    filter_upwards [(hdensity theta htheta).2.1] with x hx
    exact Real.sq_sqrt hx
  have huInt (theta : Vec p) (htheta : theta ∈ Theta) :
      (∫⁻ x, ENNReal.ofReal (u theta x ^ 2) ∂mu) = 1 := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (density theta x) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [huSq theta htheta] with x hx
        rw [hx]
      _ = (P theta : Measure X) Set.univ := by
        rw [(hdensity theta htheta).2.2, withDensity_apply _ MeasurableSet.univ]
        simp
      _ = 1 := by simp
  have hEval (t : Vec p) (x : X) :
      scoreEval score t x = inner ℝ (score x) t := by
    simp [scoreEval, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hEvalBound (t : Vec p) (x : X) :
      |scoreEval score t x| ≤ ‖t‖ * ‖score x‖ := by
    rw [hEval, mul_comm]
    exact abs_real_inner_le_norm _ _
  have hLpFormula {E : Type} [SeminormedAddGroup E] (f : X → E) (m : Measure X) :
      eLpNorm f 2 m = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂m) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htwo]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  have huLp (theta : Vec p) (htheta : theta ∈ Theta) : eLpNorm (u theta) 2 mu = 1 := by
    rw [hLpFormula (u theta) mu]
    have heq : (∫⁻ x, ENNReal.ofReal (‖u theta x‖ ^ 2) ∂mu) =
        ∫⁻ x, ENNReal.ofReal (u theta x ^ 2) ∂mu := by
      apply lintegral_congr
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [heq, huInt theta htheta]
    simp
  let G (x : X) := ‖score x‖ * u theta0 x
  have hGM : Measurable G := hscore.norm.mul (huM theta0 hzero)
  have hGnonneg (x : X) : 0 ≤ G x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hGLp : eLpNorm G 2 mu = eLpNorm score 2 (P theta0 : Measure X) := by
    rw [hLpFormula G mu, hLpFormula score (P theta0 : Measure X), (hdensity theta0 hzero).2.2,
      lintegral_withDensity_eq_lintegral_mul mu (hdensity theta0 hzero).1.ennreal_ofReal
        (hscore.norm.pow_const 2).ennreal_ofReal]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [huSq theta0 hzero] with x hx
    change ENNReal.ofReal (‖G x‖ ^ 2) =
      ENNReal.ofReal (density theta0 x) * ENNReal.ofReal (‖score x‖ ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hGnonneg x)]
    change ENNReal.ofReal ((‖score x‖ * u theta0 x) ^ 2) = _
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), hx, mul_comm]
  let d (t : Vec p) : X → ℝ := u (theta0 + t) - u theta0
  let w (t : Vec p) (x : X) := (1 / 2 : ℝ) * scoreEval score t x * u theta0 x
  let r (t : Vec p) : X → ℝ := d t - w t
  let C := (eLpNorm G 2 mu).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hGtop : eLpNorm G 2 mu ≠ ⊤ := by rw [hGLp]; exact hscoreL2.eLpNorm_ne_top
  have huMem (theta : Vec p) (htheta : theta ∈ Theta) : MemLp (u theta) 2 mu :=
    ⟨(huM theta htheta).aestronglyMeasurable, by rw [huLp theta htheta]; norm_num⟩
  have hwM (t : Vec p) : Measurable (w t) := by
    have hS : Measurable (scoreEval score t) := by
      simpa only [hEval] using (hscore.inner (measurable_const : Measurable (fun _ : X => t)))
    exact (measurable_const.mul hS).mul (huM theta0 hzero)
  have hwLp (t : Vec p) : eLpNorm (w t) 2 mu ≤ ENNReal.ofReal (C * ‖t‖) := by
    calc
      eLpNorm (w t) 2 mu ≤ eLpNorm (‖t‖ • G) 2 mu := by
        apply eLpNorm_mono
        intro x
        change ‖(1 / 2 : ℝ) * scoreEval score t x * u theta0 x‖ ≤ ‖‖t‖ * G x‖
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (Real.sqrt_nonneg (density theta0 x)), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (hGnonneg x))]
        calc
          _ ≤ |scoreEval score t x| * u theta0 x := by
            have hx := abs_nonneg (scoreEval score t x)
            gcongr
            linarith
          _ ≤ _ := by
            unfold G
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hEvalBound t x) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg t),
          mul_comm, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hGtop]
  have hwMem (t : Vec p) : MemLp (w t) 2 mu :=
    ⟨(hwM t).aestronglyMeasurable, (hwLp t).trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)⟩
  have hdMem (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (d t) 2 mu :=
    (huMem _ ht).sub (huMem _ hzero)
  have hrMem (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (r t) 2 mu :=
    (hdMem t ht).sub (hwMem t)
  have hdLp (t : Vec p) (ht : theta0 + t ∈ Theta) :
      (eLpNorm (d t) 2 mu).toReal ≤ (eLpNorm (r t) 2 mu).toReal + C * ‖t‖ := by
    have heq : d t = r t + w t := by
      funext x
      change d t x = d t x - w t x + w t x
      ring
    have hle : eLpNorm (d t) 2 mu ≤ eLpNorm (r t) 2 mu + ENNReal.ofReal (C * ‖t‖) := by
      conv_lhs => rw [heq]
      exact (eLpNorm_add_le (hrMem t ht).aestronglyMeasurable (hwMem t).aestronglyMeasurable
        (by norm_num)).trans (add_le_add_right (hwLp t) _)
    have hfin : eLpNorm (r t) 2 mu + ENNReal.ofReal (C * ‖t‖) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨(hrMem t ht).eLpNorm_lt_top,
        lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top⟩
    simpa only [ENNReal.toReal_add (hrMem t ht).eLpNorm_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg t))] using
      ENNReal.toReal_mono hfin.ne hle
  have hSquare (f : X → ℝ) :
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂mu) = eLpNorm f 2 mu ^ 2 := by
    rw [hLpFormula f mu, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [Real.norm_eq_abs]
  have hCS (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| ∂mu) ≤
        eLpNorm f 2 mu * eLpNorm g 2 mu := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq mu Real.HolderConjugate.two_two
      hf.abs.ennreal_ofReal.aemeasurable hg.abs.ennreal_ofReal.aemeasurable
    simpa only [hLpFormula f mu, hLpFormula g mu, Real.norm_eq_abs,
      ← ENNReal.rpow_natCast _ 2, ENNReal.ofReal_pow (abs_nonneg _) 2] using h
  have hrem (t : Vec p) (ht : theta0 + t ∈ Theta) :
      (∫⁻ x, ENNReal.ofReal
        |density (theta0 + t) x - density theta0 x - scoreEval score t x * density theta0 x| ∂mu) ≤
      ENNReal.ofReal (2 * (eLpNorm (r t) 2 mu).toReal + (eLpNorm (d t) 2 mu).toReal ^ 2) := by
    have hdM : Measurable (d t) := (huM _ ht).sub (huM _ hzero)
    have hrM : Measurable (r t) := hdM.sub (hwM t)
    have hmulM : Measurable (fun x => ENNReal.ofReal |u theta0 x| * ENNReal.ofReal |r t x|) :=
      (huM _ hzero).abs.ennreal_ofReal.mul hrM.abs.ennreal_ofReal
    calc
      _ ≤ ∫⁻ x, 2 * (ENNReal.ofReal |u theta0 x| * ENNReal.ofReal |r t x|) +
          ENNReal.ofReal (d t x ^ 2) ∂mu := by
        apply lintegral_mono_ae
        filter_upwards [huSq (theta0 + t) ht, huSq theta0 hzero] with x htx h0x
        have heq : density (theta0 + t) x - density theta0 x -
            scoreEval score t x * density theta0 x = 2 * u theta0 x * r t x + d t x ^ 2 := by
          rw [← htx, ← h0x]
          change _ = 2 * u theta0 x * ((u (theta0 + t) x - u theta0 x) -
            (1 / 2 : ℝ) * scoreEval score t x * u theta0 x) +
            (u (theta0 + t) x - u theta0 x) ^ 2
          ring
        rw [heq]
        refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq ?_
        rw [abs_of_nonneg (sq_nonneg (d t x)), ENNReal.ofReal_add (abs_nonneg _) (sq_nonneg _),
          abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ 2 * eLpNorm (r t) 2 mu + eLpNorm (d t) 2 mu ^ 2 := by
        rw [lintegral_add_left (measurable_const.mul hmulM), lintegral_const_mul 2 hmulM, hSquare]
        have hh := hCS (u theta0) (r t) (huM _ hzero) hrM
        rw [huLp _ hzero, one_mul] at hh
        gcongr
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (sq_nonneg _),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hrMem t ht).eLpNorm_ne_top,
          ENNReal.ofReal_toReal (hdMem t ht).eLpNorm_ne_top]
  let D : Set (Vec p) := {t | theta0 + t ∈ Theta}
  let A : ℝ := 1 + C
  have hA : 0 < A := by dsimp [A]; linarith
  let eta : ℝ := b / (2 * A ^ 2)
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hscale : A ^ 2 * eta = b / 2 := by
    dsimp [eta]
    field_simp
  have hLittle (a : ℝ) (ha : 0 < a) : ∀ᶠ t in nhdsWithin (0 : Vec p) D,
      (eLpNorm (r t) 2 mu).toReal ≤ a * ‖t‖ := by
    unfold DQM at hdqm
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hdqm.def ha
  have hD : ∀ᶠ t in nhdsWithin (0 : Vec p) D, t ∈ D := self_mem_nhdsWithin
  have hball : ∀ᶠ t in nhdsWithin (0 : Vec p) D, ‖t‖ < eta := by
    have hh : Metric.ball (0 : Vec p) eta ∈ nhdsWithin (0 : Vec p) D :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ heta)
    filter_upwards [hh] with t ht
    change dist t 0 < eta at ht
    simpa only [dist_zero_right] using ht
  change ∀ᶠ t in nhdsWithin (0 : Vec p) D, _
  filter_upwards [hD, hLittle 1 (by norm_num), hLittle (b / 4) (by positivity), hball] with t ht h1 hb4 he
  change theta0 + t ∈ Theta at ht
  refine (hrem t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hdn : (eLpNorm (d t) 2 mu).toReal ≤ A * ‖t‖ := by
    calc
      _ ≤ (eLpNorm (r t) 2 mu).toReal + C * ‖t‖ := hdLp t ht
      _ ≤ 1 * ‖t‖ + C * ‖t‖ := by linarith
      _ = _ := by dsimp [A]; ring
  have hdsq : (eLpNorm (d t) 2 mu).toReal ^ 2 ≤ (A * ‖t‖) ^ 2 := by
    have hn : 0 ≤ (eLpNorm (d t) 2 mu).toReal := ENNReal.toReal_nonneg
    gcongr
  have hquad : (A * ‖t‖) ^ 2 ≤ b / 2 * ‖t‖ := by
    calc
      _ = A ^ 2 * ‖t‖ * ‖t‖ := by ring
      _ ≤ A ^ 2 * eta * ‖t‖ := by gcongr
      _ = _ := by rw [hscale]
  linarith
  /- @proof-region region.target-node.session.20057793eaaf1aa3 end -/

end Statlib.Imported

