import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_3908839123_896fdbea_2a19353e
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ExternalNodes.Node_6515c10a3b2a6920f75d


set_option maxHeartbeats 8000000
set_option maxSynthPendingDepth 3

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem logconcave_gaussian_tilt_directional_covariance_b3040886 : ∀ (d : ℕ) (hd : 1 ≤ d) (w : Support d → ℝ)
    (hw_meas : Measurable w)
    (hw_range : ∀ g : Support d, 0 ≤ w g ∧ w g ≤ 1)
    (hw_log_concave : ∀ (x y : Support d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (w x) (1 - t) * Real.rpow (w y) t ≤ w ((1 - t) • x + t • y))
    (a : Fin d → ℝ),
    let p : ℝ := ∫ g : Support d, w g ∂(standardLaw d)
    0 < p →
      let mu : Support d := p⁻¹ • (∫ g : Support d, w g • g ∂(standardLaw d))
      let ell : Support d → ℝ := fun g =>
        ∑ i : Fin d, a i * EuclideanSpace.equiv (Fin d) ℝ g i
      (∫ g : Support d, (ell g ^ (2 : ℕ) - ∑ i : Fin d, a i ^ (2 : ℕ)) * w g
        ∂(standardLaw d)) ≤ p * ell mu ^ (2 : ℕ) := by
  /- @proof-region region.target-node.session.85f26f8b557ce4be begin -/
  intro d hd w hw_meas hw_range hw_log_concave a p hp mu ell
  let v : Support d := (EuclideanSpace.equiv (Fin d) ℝ).symm a
  let L : Support d →L[ℝ] ℝ := (innerSL ℝ) v
  have hL (g : Support d) : L g = ell g := by
    change ((innerSL ℝ) v) g = _
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp [v, ell, mul_comm]
  have hv : ‖v‖ ^ 2 = ∑ i : Fin d, a i ^ (2 : ℕ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [v, pow_two]
  let F : Support d × Support d → ℝ := fun u => w u.1 * Real.exp (-‖u.1 - u.2‖ ^ 2 / 2)
  have hF0 (u : Support d × Support d) : 0 ≤ F u :=
    mul_nonneg (hw_range u.1).1 (Real.exp_pos _).le
  have hFm : Measurable F := by
    dsimp [F]
    fun_prop
  have hFl (u z : Support d × Support d) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      Real.rpow (F u) (1 - t) * Real.rpow (F z) t ≤ F ((1 - t) • u + t • z) := by
    have ht' : 0 ≤ 1 - t := by linarith
    have hn : ‖(1-t) • (u.1-u.2) + t • (z.1-z.2)‖ ≤
        (1-t)*‖u.1-u.2‖ + t*‖z.1-z.2‖ := by
      calc
        _ ≤ ‖(1-t) • (u.1-u.2)‖ + ‖t • (z.1-z.2)‖ := norm_add_le _ _
        _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.le]
    have hsq : ‖(1-t) • (u.1-u.2) + t • (z.1-z.2)‖ ^ 2 ≤
        (1-t)*‖u.1-u.2‖^2 + t*‖z.1-z.2‖^2 := by
      calc
        _ ≤ ((1-t)*‖u.1-u.2‖ + t*‖z.1-z.2‖)^2 := by
          gcongr
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg ht' ht.le) (sq_nonneg (‖u.1-u.2‖ - ‖z.1-z.2‖))]
    have hsub : ((1-t) • u.1 + t • z.1) - ((1-t) • u.2 + t • z.2) =
        (1-t) • (u.1-u.2) + t • (z.1-z.2) := by module
    change Real.rpow (w u.1 * Real.exp _) (1-t) * Real.rpow (w z.1 * Real.exp _) t ≤
      w ((1-t) • u.1 + t • z.1) * Real.exp (-‖((1-t) • u.1 + t • z.1) - ((1-t) • u.2 + t • z.2)‖^2 / 2)
    change (w u.1 * Real.exp (-‖u.1-u.2‖^2/2)) ^ (1-t) *
      (w z.1 * Real.exp (-‖z.1-z.2‖^2/2)) ^ t ≤ _
    rw [hsub, Real.mul_rpow (hw_range u.1).1 (Real.exp_pos _).le,
      Real.mul_rpow (hw_range z.1).1 (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    refine mul_le_mul (hw_log_concave u.1 z.1 t ht ht1) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hw_range _).1
    linarith
  obtain ⟨C, hC, hLaw⟩ := standard_law_gaussian_volume_density_896fdbea d hd
  let H : Support d → ℝ := fun z => ∫ g : Support d, F (g,z)
  have hH0 (z : Support d) : 0 ≤ H z := integral_nonneg (fun g => hF0 (g,z))
  let J : ℝ → ℝ := fun t => ∫ g : Support d,
    w g * Real.exp (t * L g - t^2 * ‖v‖^2 / 2) ∂(standardLaw d)
  have hJ0 : J 0 = p := by simp [J, p]
  have hsqShift (g : Support d) (t : ℝ) :
      -‖g - t • v‖ ^ 2 / 2 = -‖g‖ ^ 2 / 2 + (t * L g - t^2 * ‖v‖^2 / 2) := by
    rw [norm_sub_sq_real, norm_smul]
    change _ = -‖g‖ ^ 2 / 2 + (t * ((innerSL ℝ) v) g - t^2 * ‖v‖^2 / 2)
    rw [innerSL_apply_apply]
    simp [inner_smul_right, real_inner_comm, Real.norm_eq_abs, mul_pow]
    ring
  let k : Support d → ℝ := fun g => Real.exp (-‖g‖^2 / 2)
  have hkm : Measurable k := by dsimp [k]; fun_prop
  letI : IsProbabilityMeasure (standardLaw d) := by
    unfold standardLaw Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    apply Measure.isProbabilityMeasure_map
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.aemeasurable
  have hik : Integrable k volume := by
    have hf : HasFiniteIntegral (fun g => C * k g) volume := by
      refine (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun g =>
        mul_nonneg hC.le (Real.exp_pos _).le))).2 ?_
      change (∫⁻ g : Support d, ENNReal.ofReal (C * Real.exp (-‖g‖^2/2))) < ⊤
      rw [← Measure.restrict_univ (μ := (volume : Measure (Support d))),
        ← withDensity_apply _ MeasurableSet.univ, ← hLaw]
      simp
    have hi : Integrable (fun g => C * k g) volume :=
      ⟨(measurable_const.mul hkm).aestronglyMeasurable, hf⟩
    convert hi.const_mul C⁻¹ using 1
    ext g
    simp [hC.ne']
  have hFi (z : Support d) : Integrable (fun g : Support d => F (g,z)) volume := by
    refine (hik.comp_sub_right z).mono' ?_ (Filter.Eventually.of_forall fun g => ?_)
    · change AEStronglyMeasurable (fun g : Support d => w g * k (g-z)) volume
      exact (hw_meas.mul (hkm.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hw_range g).2
  have hJH (t : ℝ) : J t = C * H (t • v) := by
    dsimp [J, H]
    rw [hLaw, integral_withDensity_eq_integral_toReal_smul
      (measurable_const.mul hkm).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.exp_pos _).le)]
    change (C * k g) * (w g * Real.exp _) = C * (w g * Real.exp (-‖g-t • v‖^2/2))
    rw [hsqShift, Real.exp_add]
    dsimp [k]
    ring
  have hJmid (t : ℝ) : J t * J (-t) ≤ p^2 := by
    have hm := ext_prekopa_s_marginal_log_concavity_theorem_32_6515c10a
      d d hd hd F hF0 hFm hFl hFi (t • v) ((-t) • v) (1/2) (by norm_num) (by norm_num)
    change Real.rpow (H (t • v)) (1-1/2) * Real.rpow (H ((-t) • v)) (1/2) ≤
      H ((1-1/2 : ℝ) • (t • v) + (1/2 : ℝ) • ((-t) • v)) at hm
    have he : (1-1/2 : ℝ) • (t • v) + (1/2 : ℝ) • ((-t) • v) = 0 := by module
    rw [he] at hm
    have htneg : -(t • v) = (-t) • v := by module
    norm_num at hm
    rw [htneg] at hm
    change (H (t • v)) ^ (1/2 : ℝ) * (H ((-t) • v)) ^ (1/2 : ℝ) ≤ H 0 at hm
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hm
    have hs : (√(H (t • v)) * √(H ((-t) • v)))^2 ≤ (H 0)^2 := by gcongr
    rw [mul_pow, Real.sq_sqrt (hH0 _), Real.sq_sqrt (hH0 _)] at hs
    have h0 := hJH 0
    rw [hJ0, zero_smul] at h0
    rw [hJH, hJH, h0]
    calc
      _ = C^2 * (H (t • v) * H ((-t) • v)) := by ring
      _ ≤ C^2 * (H 0)^2 := by gcongr
      _ = _ := by ring
  have hexp (c : ℝ) (hc : 0 ≤ c) :
      Integrable (fun g : Support d => Real.exp (c * ‖g‖)) (standardLaw d) := by
    let T := (EuclideanSpace.equiv (Fin d) ℝ).symm
    have hm : Measurable (fun g : Support d => Real.exp (c * ‖g‖)) := by fun_prop
    change Integrable _ (Measure.map T (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
    rw [integrable_map_measure hm.aestronglyMeasurable T.continuous.measurable.aemeasurable]
    refine (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
      d (c * ‖T.toContinuousLinearMap‖) (by positivity)).mono' ?_ ?_
    · exact (hm.comp T.continuous.measurable).aestronglyMeasurable
    · filter_upwards with x
      change ‖Real.exp (c * ‖T x‖)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm x) hc
  let b : ℝ := ‖v‖^2
  have hb : 0 ≤ b := sq_nonneg _
  let E : ℝ → Support d → ℝ := fun t g => t * L g - t^2 * b / 2
  let D : ℝ → Support d → ℝ := fun t g => L g - t*b
  let f : ℝ → Support d → ℝ := fun t g => w g * Real.exp (E t g)
  let f₁ : ℝ → Support d → ℝ := fun t g => f t g * D t g
  let f₂ : ℝ → Support d → ℝ := fun t g => f t g * ((D t g)^2 - b)
  have hf' (t : ℝ) (g : Support d) : HasDerivAt (fun s => f s g) (f₁ t g) t := by
    have h := ((hasDerivAt_id t).mul_const (L g)).sub
      ((((hasDerivAt_id t).pow 2).mul_const b).div_const 2)
    have he : HasDerivAt (fun s => E s g) (D t g) t := by
      convert h using 1 <;> simp [E, D] <;> ring
    convert (he.exp.const_mul (w g)) using 1 <;> simp [f₁, f, mul_assoc]
  have hf₁' (t : ℝ) (g : Support d) : HasDerivAt (fun s => f₁ s g) (f₂ t g) t := by
    have h : HasDerivAt (fun s => D s g) (-b) t := by
      convert ((hasDerivAt_const t (L g)).sub ((hasDerivAt_id t).mul_const b)) using 1 <;> simp [D]
    convert (hf' t g).mul h using 1 <;> simp [f₂, f₁] <;> ring
  have hfm (t : ℝ) : Measurable (f t) := by dsimp [f, E]; fun_prop
  have hf₁m (t : ℝ) : Measurable (f₁ t) := by dsimp [f₁, D]; fun_prop
  have hf₂m (t : ℝ) : Measurable (f₂ t) := by dsimp [f₂, D]; fun_prop
  let Q : Support d → ℝ := fun g => ‖L‖ * ‖g‖ + b
  let B : Support d → ℝ := fun g => (2+b) * Real.exp (2 * Q g)
  have hBi : Integrable B (standardLaw d) := by
    convert (hexp (2 * ‖L‖) (by positivity)).const_mul ((2+b) * Real.exp (2*b)) using 1
    ext g
    dsimp [B, Q]
    rw [show 2 * (‖L‖ * ‖g‖ + b) = 2*b + (2*‖L‖)*‖g‖ by ring, Real.exp_add]
    ring
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (g : Support d) :
      ‖f t g‖ ≤ B g ∧ ‖f₁ t g‖ ≤ B g ∧ ‖f₂ t g‖ ≤ B g := by
    have haq : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hLg : |L g| ≤ ‖L‖ * ‖g‖ := L.le_opNorm g
    have hQ : 0 ≤ Q g := add_nonneg (by positivity) hb
    have htL : |t * L g| ≤ ‖L‖ * ‖g‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) haq).trans hLg
    have hE : E t g ≤ Q g := by
      have hh : 0 ≤ t^2*b/2 := by positivity
      dsimp [E, Q]
      linarith [le_abs_self (t * L g)]
    have hD : |D t g| ≤ Q g := by
      dsimp [D, Q]
      calc
        _ ≤ |L g| + |t*b| := abs_sub ..
        _ ≤ ‖L‖ * ‖g‖ + b := by
          rw [abs_mul, abs_of_nonneg hb]
          exact add_le_add hLg (mul_le_of_le_one_left hb haq)
    have hQe : Q g ≤ Real.exp (Q g) := by linarith [Real.add_one_le_exp (Q g)]
    have h1e : 1 ≤ Real.exp (Q g) := by linarith [Real.add_one_le_exp (Q g)]
    have hQ2 : (Q g)^2 ≤ 2 * Real.exp (Q g) := by
      have hh := Real.pow_div_factorial_le_exp (Q g) hQ 2
      norm_num at hh
      linarith
    have hfB : ‖f t g‖ ≤ Real.exp (Q g) := by
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (hw_range g).1, abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (hw_range g).2).trans
        (Real.exp_le_exp.mpr hE)
    have hD2 : |(D t g)^2 - b| ≤ (2+b) * Real.exp (Q g) := by
      have hs : (D t g)^2 ≤ (Q g)^2 := by
        calc
          _ = |D t g|^2 := by simp
          _ ≤ _ := by gcongr
      calc
        _ ≤ |(D t g)^2| + |b| := abs_sub ..
        _ = (D t g)^2 + b := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hb]
        _ ≤ 2 * Real.exp (Q g) + b * Real.exp (Q g) :=
          add_le_add (hs.trans hQ2) (by simpa using mul_le_mul_of_nonneg_left h1e hb)
        _ = _ := by ring
    have hBe : B g = Real.exp (Q g) * ((2+b) * Real.exp (Q g)) := by
      dsimp [B]
      rw [two_mul, Real.exp_add]
      ring
    have heB : Real.exp (Q g) ≤ (2+b) * Real.exp (Q g) := by
      nlinarith [mul_nonneg hb (Real.exp_pos (Q g)).le, Real.exp_pos (Q g)]
    rw [hBe]
    have h1B : 1 ≤ (2+b) * Real.exp (Q g) := h1e.trans heB
    refine ⟨hfB.trans ?_, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left h1B (Real.exp_pos (Q g)).le
    · change ‖f t g * D t g‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (D t g)]
      exact mul_le_mul hfB ((hD.trans hQe).trans heB) (abs_nonneg _) (Real.exp_pos _).le
    · change ‖f t g * ((D t g)^2 - b)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs ((D t g)^2-b)]
      exact mul_le_mul hfB hD2 (abs_nonneg _) (Real.exp_pos _).le
  let J₁ : ℝ → ℝ := fun t => ∫ g : Support d, f₁ t g ∂(standardLaw d)
  let J₂ : ℝ → ℝ := fun t => ∫ g : Support d, f₂ t g ∂(standardLaw d)
  have hJ' (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt J (J₁ t) t := by
    have hs := Ioo_mem_nhds ht.1 ht.2
    have hi := hBi.mono' (hfm t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => (hbound t ht g).1)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f₁)
      (bound := B) hs (Filter.Eventually.of_forall fun s => (hfm s).aestronglyMeasurable)
      hi (hf₁m t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g s hs => (hbound s hs g).2.1)
      hBi (Filter.Eventually.of_forall fun g s _ => hf' s g)).2
  have hJ₁' (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt J₁ (J₂ t) t := by
    have hs := Ioo_mem_nhds ht.1 ht.2
    have hi := hBi.mono' (hf₁m t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => (hbound t ht g).2.1)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f₁) (F' := f₂)
      (bound := B) hs (Filter.Eventually.of_forall fun s => (hf₁m s).aestronglyMeasurable)
      hi (hf₂m t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g s hs => (hbound s hs g).2.2)
      hBi (Filter.Eventually.of_forall fun g s _ => hf₁' s g)).2
  have hJ₂0 : J₂ 0 = ∫ g : Support d, (ell g ^ 2 - ∑ i : Fin d, a i ^ 2) * w g ∂(standardLaw d) := by
    apply integral_congr_ae
    filter_upwards with g
    simp [f₂, f, E, D, b, hL, hv, mul_comm]
  have hwg : Integrable (fun g : Support d => w g • g) (standardLaw d) := by
    refine (hexp 1 (by norm_num)).mono' (hw_meas.smul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_range g).1, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw_range g).2).trans
      (by linarith [Real.add_one_le_exp ‖g‖])
  have hJ₁0 : J₁ 0 = p * ell mu := by
    calc
      J₁ 0 = ∫ g : Support d, L (w g • g) ∂(standardLaw d) := by
        apply integral_congr_ae
        filter_upwards with g
        simp [f₁, f, E, D]
      _ = L (∫ g : Support d, w g • g ∂(standardLaw d)) := L.integral_comp_comm hwg
      _ = _ := by
        rw [← hL]
        change _ = p * L (p⁻¹ • (∫ g : Support d, w g • g ∂(standardLaw d)))
        simp [hp.ne']
  let K : ℝ → ℝ := fun t => J t * J (-t)
  let K₁ : ℝ → ℝ := fun t => J₁ t * J (-t) - J t * J₁ (-t)
  have hneg (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : -t ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hK' (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt K (K₁ t) t := by
    have h := (hJ' t ht).mul ((hJ' (-t) (hneg t ht)).comp t (hasDerivAt_id t).neg)
    convert h using 1
    simp [K₁, sub_eq_add_neg, mul_neg]
  have h00 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hK₁' : HasDerivAt K₁ (2 * (p * J₂ 0 - (J₁ 0)^2)) 0 := by
    have hn := (hasDerivAt_id (0 : ℝ)).neg
    have h1 := (hJ₁' 0 h00).mul ((hJ' (-0) (hneg 0 h00)).comp 0 hn)
    have h2 := (hJ' 0 h00).mul ((hJ₁' (-0) (hneg 0 h00)).comp 0 hn)
    convert h1.sub h2 using 1
    simp [hJ0]
    ring
  have hK₁0 : K₁ 0 = 0 := by simp [K₁, mul_comm]
  have hKmax (t : ℝ) : K t ≤ K 0 := by simpa [K, hJ0, pow_two] using hJmid t
  have hsecond : 2 * (p * J₂ 0 - (J₁ 0)^2) ≤ 0 := by
    by_contra! hp2
    have hp2ev : ∀ᶠ z : ℝ in nhds (2 * (p * J₂ 0 - (J₁ 0)^2)), 0 < z := by
      have he : ∀ᶠ z : ℝ in nhds (2 * (p * J₂ 0 - (J₁ 0)^2)),
          z ∈ Set.Ioo 0 (2 * (p * J₂ 0 - (J₁ 0)^2) + 1) := Ioo_mem_nhds hp2 (lt_add_one _)
      exact he.mono fun _ hz => hz.1
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), 0 < slope K₁ 0 x :=
      hK₁'.tendsto_slope.eventually hp2ev
    have hev' : ∀ᶠ x : ℝ in nhds 0, x ∈ ({0}ᶜ : Set ℝ) → 0 < slope K₁ 0 x :=
      eventually_nhdsWithin_iff.mp hev
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev'
    let t : ℝ := min u 1 / 2
    have ht0 : 0 < t := div_pos (lt_min hlu.2 (by norm_num)) (by norm_num)
    have htu : t < u := by dsimp [t]; linarith [min_le_left u (1 : ℝ), hlu.2]
    have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right u (1 : ℝ)]
    have hinside (x : ℝ) (hx : x ∈ Set.Icc 0 t) : x ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hx.1], hx.2.trans_lt ht1⟩
    obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope K K₁ ht0
      (fun x hx => (hK' x (hinside x hx)).continuousAt.continuousWithinAt)
      (fun x hx => hK' x (hinside x ⟨hx.1.le, hx.2.le⟩))
    have hsl : 0 < slope K₁ 0 x :=
      hsub ⟨hlu.1.trans hx.1, hx.2.trans htu⟩ (by simpa using hx.1.ne')
    rw [slope_def_field, hK₁0, sub_zero, sub_zero] at hsl
    have hxpos : 0 < K₁ x := by
      by_contra! hh
      exact hsl.not_ge (div_nonpos_of_nonpos_of_nonneg hh hx.1.le)
    rw [hxe, sub_zero] at hxpos
    exact hxpos.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hKmax t)) ht0.le)
  rw [← hJ₂0]
  have hlast : p * J₂ 0 ≤ p * (p * ell mu ^ 2) := by
    calc
      p * J₂ 0 ≤ (J₁ 0)^2 := by linarith only [hsecond]
      _ = p * (p * ell mu ^ 2) := by rw [hJ₁0]; ring
  by_contra! hh
  exact hlast.not_gt (mul_lt_mul_of_pos_left hh hp)
  /- @proof-region region.target-node.session.85f26f8b557ce4be end -/

end

end Statlib.Imported

