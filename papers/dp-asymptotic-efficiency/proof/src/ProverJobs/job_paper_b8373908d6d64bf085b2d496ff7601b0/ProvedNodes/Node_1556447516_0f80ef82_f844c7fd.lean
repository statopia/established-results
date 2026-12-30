import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem dqm_categorical_derivative_0f80ef82 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (theta0 : Vec p) (Theta : Set (Vec p))
    (hTheta : Theta ∈ 𝓝 theta0) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (reference : ProbabilityMeasure X)
    (hreference : P theta0 = reference)
    (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      FrozenComparison.HasDensity (P theta : Measure X) mu (density theta))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (reference : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (part : PositivePartition (reference : Measure X)),
    HasFDerivWithinAt
      (fun theta : Vec p => categoricalProb part (P theta : Measure X))
      (categoricalDerivative part score) Theta theta0 := by
  /- @proof-region region.target-node.session.8165aad3eb7b221f begin -/
  intro X _ p theta0 Theta hTheta hzero P reference hreference mu density hdensity score
    hscore hscoreL2 hdqm part
  let coord (i : Fin p) : Vec p →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).toContinuousLinearMap
  have hcoord (i : Fin p) : Integrable (fun x => score x i) (reference : Measure X) := by
    have hi : Integrable score (reference : Measure X) := hscoreL2.integrable (by norm_num)
    change Integrable (fun x => coord i (score x)) (reference : Measure X)
    exact (coord i).integrable_comp hi
  have hcell (j : Fin part.size) : MeasurableSet (cell part j) :=
    part.measurable_label (MeasurableSet.singleton j)
  have hderiv (t : Vec p) (j : Fin part.size) :
      categoricalDerivative part score t j = cellShift part score t j := by
    change (Matrix.toEuclideanLin (fun j i =>
      ∫ x in cell part j, score x i ∂(reference : Measure X))) t j = _
    rw [Matrix.toEuclideanLin_apply]
    change (∑ i : Fin p, (∫ x in cell part j, score x i ∂(reference : Measure X)) * t i) = _
    unfold cellShift scoreEval
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, mul_comm]
    · intro i _
      exact (hcoord i).restrict.const_mul (t i)
  have htransfer (theta : Vec p) (htheta : theta ∈ Theta) (g : X → ℝ)
      (hg : Integrable g (P theta : Measure X)) :
      Integrable (fun x => density theta x * g x) mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    rw [he] at hg
    have hi := (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top : ∀ x : X,
        ENNReal.ofReal (density theta x) < ⊤))).mp hg
    apply hi.congr
    filter_upwards [hn] with x hx
    change (ENNReal.ofReal (density theta x)).toReal * g x = _
    rw [ENNReal.toReal_ofReal hx]
  have hdenInt (theta : Vec p) (htheta : theta ∈ Theta) : Integrable (density theta) mu := by
    simpa only [mul_one] using htransfer theta htheta (fun _ => 1) (integrable_const 1)
  let u (theta : Vec p) (x : X) := Real.sqrt (density theta x)
  have hu (theta : Vec p) (htheta : theta ∈ Theta) : MemLp (u theta) 2 mu := by
    obtain ⟨hm, hn, _⟩ := hdensity theta htheta
    apply (memLp_two_iff_integrable_sq hm.sqrt.aestronglyMeasurable).mpr
    apply (hdenInt theta htheta).congr
    filter_upwards [hn] with x hx
    exact (Real.sq_sqrt hx).symm
  have hmass (theta : Vec p) (htheta : theta ∈ Theta) (j : Fin part.size) :
      (P theta : Measure X).real (cell part j) = ∫ x in cell part j, density theta x ∂mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    change ((P theta : Measure X) (cell part j)).toReal = _
    rw [he, withDensity_apply _ (hcell j), integral_eq_lintegral_of_nonneg_ae]
    · exact ae_restrict_of_ae hn
    · exact hm.aestronglyMeasurable
  have hchange (theta : Vec p) (htheta : theta ∈ Theta) (s : Set X)
      (hs : MeasurableSet s) (g : X → ℝ) :
      (∫ x in s, g x ∂(P theta : Measure X)) = ∫ x in s, density theta x * g x ∂mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    rw [he, restrict_withDensity hs, integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hn (s := s)] with x hx
    change (ENNReal.ofReal (density theta x)).toReal * g x = _
    rw [ENNReal.toReal_ofReal hx]
  have hchange0 (g : X → ℝ) :
      (∫ x, g x ∂(reference : Measure X)) = ∫ x, density theta0 x * g x ∂mu := by
    simpa [hreference] using hchange theta0 hzero Set.univ MeasurableSet.univ g
  let a (t : Vec p) (x : X) := scoreEval score t x
  have hainner (t : Vec p) (x : X) : a t x = inner ℝ (score x) t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have ham (t : Vec p) : Measurable (a t) := by
    have he : a t = fun x => inner ℝ (score x) t := funext (hainner t)
    rw [he]
    exact hscore.inner measurable_const
  have hab (t : Vec p) (x : X) : ‖a t x‖ ≤ ‖t‖ * ‖score x‖ := by
    rw [hainner, mul_comm]
    exact norm_inner_le_norm (score x) t
  have ha (t : Vec p) : MemLp (a t) 2 (reference : Measure X) := by
    apply (hscoreL2.norm.const_mul ‖t‖).mono (ham t).aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hab t x
  let b (t : Vec p) (x : X) := (1 / 2 : ℝ) * a t x * u theta0 x
  have hb (t : Vec p) : MemLp (b t) 2 mu := by
    have hi : Integrable (fun x => density theta0 x * (a t x) ^ 2) mu := by
      apply htransfer theta0 hzero
      rw [hreference]
      exact (ha t).integrable_sq
    have hbu : MemLp (fun x => a t x * u theta0 x) 2 mu := by
      apply (memLp_two_iff_integrable_sq ((ham t).mul (hdensity theta0 hzero).1.sqrt).aestronglyMeasurable).mpr
      apply hi.congr
      filter_upwards [(hdensity theta0 hzero).2.1] with x hx
      change _ = (a t x * Real.sqrt (density theta0 x)) ^ 2
      rw [mul_pow, Real.sq_sqrt hx, mul_comm]
    simpa only [b, mul_assoc] using hbu.const_mul (1 / 2 : ℝ)
  let N (f : X → ℝ) := (eLpNorm f 2 mu).toReal
  have hN (f : X → ℝ) (hf : MemLp f 2 mu) : N f = √(∫ x, (f x) ^ 2 ∂mu) := by
    dsimp only [N]
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  let C : ℝ := √(∫ x, ‖score x‖ ^ 2 ∂(reference : Measure X))
  have hNb (t : Vec p) : N (b t) ≤ (C / 2) * ‖t‖ := by
    have he : (∫ x, b t x ^ 2 ∂mu) = (1 / 4 : ℝ) * ∫ x, a t x ^ 2 ∂(reference : Measure X) := by
      rw [hchange0 (fun x => a t x ^ 2), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(hdensity theta0 hzero).2.1] with x hx
      dsimp only [b, u]
      rw [mul_pow, Real.sq_sqrt hx]
      ring
    have hI : (∫ x, a t x ^ 2 ∂(reference : Measure X)) ≤
        ‖t‖ ^ 2 * ∫ x, ‖score x‖ ^ 2 ∂(reference : Measure X) := by
      rw [← integral_const_mul]
      apply integral_mono (ha t).integrable_sq
        (((memLp_two_iff_integrable_sq_norm hscoreL2.aestronglyMeasurable).mp hscoreL2).const_mul _)
      intro x
      have hh := hab t x
      rw [Real.norm_eq_abs] at hh
      have hs : 0 ≤ ‖t‖ * ‖score x‖ := by positivity
      have hsq := mul_le_mul hh hh (abs_nonneg (a t x)) hs
      nlinarith [sq_abs (a t x)]
    rw [hN _ (hb t), he]
    calc
      _ ≤ √((1 / 4 : ℝ) * (‖t‖ ^ 2 * ∫ x, ‖score x‖ ^ 2 ∂(reference : Measure X))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI (by norm_num))
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
          Real.sqrt_mul (sq_nonneg ‖t‖), Real.sqrt_sq (norm_nonneg t)]
        have hq : √(1 / 4 : ℝ) = 1 / 2 := by
          convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1 <;> norm_num
        rw [hq]
        dsimp only [C]
        ring
  let ell := 𝓝[ {t : Vec p | theta0 + t ∈ Theta}] (0 : Vec p)
  let d (t : Vec p) := u (theta0 + t) - u theta0
  let r (t : Vec p) := d t - b t
  have hdom : ∀ᶠ t : Vec p in ell, theta0 + t ∈ Theta := self_mem_nhdsWithin
  have hd (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (d t) 2 mu :=
    (hu _ ht).sub (hu _ hzero)
  have hr (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (r t) 2 mu :=
    (hd t ht).sub (hb t)
  have hrO : Asymptotics.IsLittleO ell (fun t => N (r t)) (id : Vec p → Vec p) := hdqm
  have hNbO : Asymptotics.IsBigO ell (fun t => N (b t)) (id : Vec p → Vec p) := by
    apply Asymptotics.IsBigO.of_bound (C / 2)
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact hNb t
  have hdO : Asymptotics.IsBigO ell (fun t => N (d t)) (id : Vec p → Vec p) := by
    refine (Asymptotics.IsBigO.of_bound 1 ?_ : Asymptotics.IsBigO ell
      (fun t => N (d t)) (fun t => N (r t) + N (b t))).trans
        (hrO.isBigO.add hNbO)
    filter_upwards [hdom] with t ht
    have he : r t + b t = d t := sub_add_cancel _ _
    have hle := eLpNorm_add_le (hr t ht).aestronglyMeasurable (hb t).aestronglyMeasurable
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [he] at hle
    have hle' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hr t ht).eLpNorm_ne_top, (hb t).eLpNorm_ne_top⟩) hle
    rw [ENNReal.toReal_add (hr t ht).eLpNorm_ne_top (hb t).eLpNorm_ne_top] at hle'
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), N] at *
    exact hle'
  have hsqO : Asymptotics.IsLittleO ell (fun t => N (d t) ^ 2) (id : Vec p → Vec p) := by
    have hn : Asymptotics.IsBigO ell (id : Vec p → Vec p) (fun t : Vec p => ‖t‖) := by
      apply Asymptotics.IsBigO.of_bound 1
      exact Eventually.of_forall fun t => by simp
    have hn2 : Asymptotics.IsLittleO ell (fun t : Vec p => ‖t‖ * ‖t‖) (id : Vec p → Vec p) := by
      have hc : Continuous (fun t : Vec p => ‖t‖) := by fun_prop
      have ht : Tendsto (fun t : Vec p => ‖t‖) ell (𝓝 0) := by
        simpa only [norm_zero] using (hc.tendsto (0 : Vec p)).mono_left nhdsWithin_le_nhds
      apply Asymptotics.IsLittleO.of_bound
      intro c hc'
      filter_upwards [(tendsto_order.mp ht).2 c hc'] with t ht'
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg t) (norm_nonneg t))] using
        mul_le_mul_of_nonneg_right ht'.le (norm_nonneg t)
    exact ((hdO.trans hn).mul (hdO.trans hn) |>.trans_isLittleO hn2).congr
      (fun t => (pow_two (N (d t))).symm) (fun _ => rfl)
  have hprod (f g : X → ℝ) (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
      Integrable (fun x => f x * g x) mu ∧
        (∫ x, ‖f x * g x‖ ∂mu) ≤ N f * N g := by
    have hi : MemLp (f * g) 1 mu := hg.mul hf
    refine ⟨memLp_one_iff_integrable.mp hi, ?_⟩
    have hle : eLpNorm (f * g) 1 mu ≤ eLpNorm f 2 mu * eLpNorm g 2 mu :=
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (f := g) (φ := f)
        hg.aestronglyMeasurable hf.aestronglyMeasurable
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle
    rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm] at hh
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg (f x * g x))
      (memLp_one_iff_integrable.mp hi).norm.aestronglyMeasurable]
    simpa only [ofReal_norm, N] using hh
  have hexp (j : Fin part.size) : Asymptotics.IsLittleO
      (𝓝[ {t : Vec p | theta0 + t ∈ Theta}] (0 : Vec p))
      (fun t : Vec p => (P (theta0 + t) : Measure X).real (cell part j) -
        (reference : Measure X).real (cell part j) - cellShift part score t j) id := by
    let K : ℝ := 2 * N (u theta0)
    have hsmall := (hrO.const_mul_left K).add hsqO
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsmall
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hdom] with t ht
    let B := cell part j
    let F (x : X) := u theta0 x * r t x
    let G (x : X) := d t x ^ 2
    have hF := hprod (u theta0) (r t) (hu _ hzero) (hr t ht)
    have hG : Integrable G mu := (hd t ht).integrable_sq
    have hFb : ‖∫ x in B, F x ∂mu‖ ≤ N (u theta0) * N (r t) := calc
      _ ≤ ∫ x in B, ‖F x‖ ∂mu := norm_integral_le_integral_norm F
      _ ≤ ∫ x, ‖F x‖ ∂mu :=
        setIntegral_le_integral hF.1.norm (Eventually.of_forall fun x => norm_nonneg (F x))
      _ ≤ _ := hF.2
    have hGb : ‖∫ x in B, G x ∂mu‖ ≤ N (d t) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => sq_nonneg (d t x))),
        hN _ (hd t ht), Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (d t x)))]
      exact setIntegral_le_integral hG (Eventually.of_forall fun x => sq_nonneg (d t x))
    have hE : ∀ᵐ x ∂mu, density (theta0 + t) x - density theta0 x - density theta0 x * a t x =
        2 * F x + G x := by
      filter_upwards [(hdensity (theta0 + t) ht).2.1, (hdensity theta0 hzero).2.1] with x ht' h0'
      change _ = 2 * (Real.sqrt (density theta0 x) *
        (Real.sqrt (density (theta0 + t) x) - Real.sqrt (density theta0 x) -
          (1 / 2 : ℝ) * a t x * Real.sqrt (density theta0 x))) +
        (Real.sqrt (density (theta0 + t) x) - Real.sqrt (density theta0 x)) ^ 2
      calc
        _ = Real.sqrt (density (theta0 + t) x) ^ 2 - Real.sqrt (density theta0 x) ^ 2 -
            Real.sqrt (density theta0 x) ^ 2 * a t x := by
          rw [Real.sq_sqrt ht', Real.sq_sqrt h0']
        _ = _ := by ring
    have hscoreCell : cellShift part score t j = ∫ x in B, density theta0 x * a t x ∂mu := by
      simpa only [cellShift, hreference] using hchange theta0 hzero B (hcell j) (a t)
    have hInta : Integrable (fun x => density theta0 x * a t x) mu := by
      apply htransfer theta0 hzero
      rw [hreference]
      exact (ha t).integrable (by norm_num)
    have hEint : (P (theta0 + t) : Measure X).real (cell part j) -
        (reference : Measure X).real (cell part j) - cellShift part score t j =
          2 * (∫ x in B, F x ∂mu) + ∫ x in B, G x ∂mu := by
      have hmass0 : (reference : Measure X).real (cell part j) =
          ∫ x in cell part j, density theta0 x ∂mu := by
        simpa only [hreference] using hmass theta0 hzero j
      rw [hmass _ ht j, hmass0, hscoreCell]
      have hleft : (∫ x in B, density (theta0 + t) x - density theta0 x -
          density theta0 x * a t x ∂mu) =
          (∫ x in B, density (theta0 + t) x ∂mu) - (∫ x in B, density theta0 x ∂mu) -
          ∫ x in B, density theta0 x * a t x ∂mu := by
        have hv : Integrable (fun x => density (theta0 + t) x - density theta0 x)
            (mu.restrict B) := ((hdenInt _ ht).sub (hdenInt _ hzero)).restrict
        have hw : Integrable (fun x => density theta0 x * a t x) (mu.restrict B) := hInta.restrict
        calc
          _ = (∫ x in B, density (theta0 + t) x - density theta0 x ∂mu) -
                ∫ x in B, density theta0 x * a t x ∂mu := integral_sub hv hw
          _ = _ := congrArg (fun z : ℝ => z - ∫ x in B, density theta0 x * a t x ∂mu)
            (integral_sub (hdenInt _ ht).restrict (hdenInt _ hzero).restrict)
      calc
        _ = ∫ x in B, density (theta0 + t) x - density theta0 x - density theta0 x * a t x ∂mu := hleft.symm
        _ = ∫ x in B, 2 * F x + G x ∂mu := integral_congr_ae (ae_restrict_of_ae hE)
        _ = _ := by
          rw [integral_add (hF.1.const_mul (2 : ℝ)).restrict hG.restrict, integral_const_mul]
    rw [hEint, one_mul]
    calc
      _ ≤ ‖2 * (∫ x in B, F x ∂mu)‖ + ‖∫ x in B, G x ∂mu‖ := norm_add_le _ _
      _ ≤ K * N (r t) + N (d t) ^ 2 := by
        dsimp only [K]
        rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hFb (by norm_num)) hGb
      _ ≤ _ := le_abs_self _
  let L := 𝓝[ {t : Vec p | theta0 + t ∈ Theta}] (0 : Vec p)
  let R (t : Vec p) := categoricalProb part (P (theta0 + t) : Measure X) -
    categoricalProb part (P theta0 : Measure X) - categoricalDerivative part score t
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin part.size => ℝ)
  have hA : Asymptotics.IsLittleO L (fun t => A (R t)) id := by
    apply Asymptotics.isLittleO_pi.mpr
    intro j
    refine (hexp j).congr (fun t => ?_) (fun _ => rfl)
    change _ = categoricalProb part (P (theta0 + t) : Measure X) j -
      categoricalProb part (P theta0 : Measure X) j - categoricalDerivative part score t j
    rw [hderiv, hreference]
    rfl
  have hR : Asymptotics.IsLittleO L R id := by
    have hb : Asymptotics.IsBigO L R (fun t => A (R t)) := by
      apply Asymptotics.IsBigO.of_bound ‖A.symm.toContinuousLinearMap‖
      exact Filter.Eventually.of_forall (fun t => by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          A.symm.toContinuousLinearMap.le_opNorm (A (R t)))
    exact hb.trans_isLittleO hA
  have ht : Tendsto (fun theta : Vec p => theta - theta0) (𝓝[Theta] theta0) L := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun theta : Vec p => theta - theta0) := by fun_prop
      simpa only [sub_self] using (hc.tendsto theta0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := theta0) (s := Theta)] with theta htheta
      change theta0 + (theta - theta0) ∈ Theta
      simpa only [add_comm theta0, sub_add_cancel] using htheta
  apply hasFDerivAtFilter_iff_isLittleO.mpr
  refine (hR.comp_tendsto ht).congr (fun theta => ?_) (fun _ => rfl)
  dsimp only [Function.comp_apply, R]
  rw [add_comm theta0, sub_add_cancel]
  /- @proof-region region.target-node.session.8165aad3eb7b221f end -/

end
end Statlib.Imported

