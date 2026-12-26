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
theorem gaussian_soft_threshold_risk_lt_tail_f49b8ece : ∀ (a : ℝ) (ha : 0 < a),
    (∫ w : ℝ, (max (|w| - a) 0) ^ 2 ∂(gaussianReal 0 1)) <
      (gaussianReal 0 1).real {w : ℝ | a < |w|} := by
  /- @proof-region region.target-node.session.a33f6bbafbef609d begin -/
  intro a ha
  let e : ℝ → ℝ := fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : ∀ x, gaussianPDFReal 0 1 x = c * e x := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, c, e]
    congr 2
    ring
  have tail_meas : MeasurableSet {x : ℝ | a < |x|} := by
    exact isOpen_lt continuous_const continuous_abs |>.measurableSet
  have tail_eq : (gaussianReal 0 1).real {x : ℝ | a < |x|} =
      c * ∫ x in {x : ℝ | a < |x|}, e x := by
    change ((gaussianReal 0 1) {x : ℝ | a < |x|}).toReal = _
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    · simp only [hp, integral_const_mul]
    · exact integral_nonneg (fun x => by rw [hp]; exact mul_nonneg hc.le (Real.exp_pos _).le)
  have risk_eq : (∫ x : ℝ, (max (|x| - a) 0) ^ 2 ∂gaussianReal 0 1) =
      c * ∫ x : ℝ, e x * (max (|x| - a) 0) ^ 2 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [hp, smul_eq_mul, mul_assoc])
  rw [risk_eq, tail_eq]
  apply mul_lt_mul_of_pos_left _ hc
  have imom (n : ℕ) : Integrable (fun x : ℝ => x ^ n * e x) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (n : ℝ)) (by
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith)
    simpa only [Real.rpow_natCast, e] using h
  have ie : Integrable e := by simpa using imom 0
  have ix : Integrable (fun x => x * e x) := by simpa using imom 1
  have il : Integrable (fun x => (x - a) * e x) := by
    simpa only [sub_mul] using ix.sub (ie.const_mul a)
  have iq : Integrable (fun x => x * (x - a) * e x) := by
    convert (imom 2).sub (ix.const_mul a) using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have ir : Integrable (fun x => (x - a) ^ 2 * e x) := by
    convert iq.sub (il.const_mul a) using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have de (x : ℝ) : HasDerivAt e (-x * e x) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert h using 1 <;> simp [e, Pi.pow_apply] <;> ring_nf
  have te : Tendsto e atTop (nhds 0) := by
    simpa only [Real.rpow_zero, one_mul, e] using
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
        (by norm_num) 0).mono_left atTop_le_cocompact
  have tx : Tendsto (fun x => x * e x) atTop (nhds 0) := by
    have h : Tendsto (fun x => |x| * e x) atTop (nhds 0) := by
      simpa only [Real.rpow_one, e] using
        (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
          (by norm_num) 1).mono_left atTop_le_cocompact
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [abs_of_nonneg hx]
  have tprod : Tendsto ((fun x : ℝ => x - a) * e) atTop (nhds 0) := by
    change Tendsto (fun x => (x - a) * e x) atTop (nhds 0)
    simpa only [mul_zero, sub_zero, sub_mul] using tx.sub (te.const_mul a)
  have tleft : Tendsto ((fun x : ℝ => x - a) * e) (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    have hcont : Continuous ((fun x : ℝ => x - a) * e) := by
      exact (continuous_id.sub continuous_const).mul
        (show Continuous e from continuous_iff_continuousAt.mpr fun x => (de x).continuousAt)
    simpa only [Pi.mul_apply, sub_self, zero_mul] using
      (hcont.tendsto a).mono_left nhdsWithin_le_nhds
  have hm : (∫ x in Set.Ioi a, x * (x - a) * e x) = ∫ x in Set.Ioi a, e x := by
    have ih : IntegrableOn ((fun _ : ℝ => (1 : ℝ)) * e +
        (fun x => x - a) * (fun x => -x * e x)) (Set.Ioi a) := by
      have heq : ((fun _ : ℝ => (1 : ℝ)) * e +
          (fun x => x - a) * (fun x => -x * e x)) =
          (fun x => e x - x * (x - a) * e x) := by
        ext x
        simp only [Pi.add_apply, Pi.mul_apply]
        ring
      rw [heq]
      exact (ie.sub iq).integrableOn
    have hint := integral_Ioi_deriv_mul_eq_sub
      (u := fun x : ℝ => x - a) (v := e)
      (u' := fun _ => 1) (v' := fun x => -x * e x)
      (fun x _ => (hasDerivAt_id x).sub_const a) (fun x _ => de x)
      ih tleft tprod
    have hz : (∫ x in Set.Ioi a, e x - x * (x - a) * e x) = 0 := by
      rw [← sub_self (0 : ℝ), ← hint]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    rw [integral_sub ie.integrableOn iq.integrableOn] at hz
    linarith
  have hpos : 0 < ∫ x in Set.Ioi a, (x - a) * e x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ il.integrableOn).2
    · have hsub : Set.Ioo (a + 1) (a + 2) ⊆
          Function.support (fun x => (x - a) * e x) ∩ Set.Ioi a := by
        intro x hx
        have hxa : a < x := by have := hx.1; linarith
        exact ⟨(mul_pos (sub_pos.mpr hxa) (Real.exp_pos _)).ne', hxa⟩
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [Real.volume_Ioo]
      apply ENNReal.ofReal_pos.mpr
      linarith
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact mul_nonneg (sub_nonneg.mpr hx.le) (Real.exp_pos _).le
  have hhalf : (∫ x in Set.Ioi a, (x - a) ^ 2 * e x) < ∫ x in Set.Ioi a, e x := by
    have heq : (∫ x in Set.Ioi a, (x - a) ^ 2 * e x) =
        (∫ x in Set.Ioi a, x * (x - a) * e x) - a * ∫ x in Set.Ioi a, (x - a) * e x := by
      rw [← integral_const_mul, ← integral_sub iq.integrableOn (il.const_mul a).integrableOn]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    rw [heq, hm]
    linarith [mul_pos ha hpos]
  let F : ℝ → ℝ := fun x => e x * (max (|x| - a) 0) ^ 2
  let R : ℝ → ℝ := fun x => (x - a) ^ 2 * e x
  let L : ℝ → ℝ := fun x => (-x - a) ^ 2 * e x
  have ep (x : ℝ) : e (-x) = e x := by
    dsimp [e]
    congr 1
    ring
  have fR : Set.EqOn F R (Set.Ioi a) := by
    intro x hx
    change a < x at hx
    simp only [F, R, abs_of_pos (ha.trans hx), max_eq_left (sub_nonneg.mpr hx.le), mul_comm]
  have fL : Set.EqOn F L (Set.Iio (-a)) := by
    intro x hx
    change x < -a at hx
    have hn : x < 0 := by linarith
    have hd : 0 ≤ -x - a := by linarith
    simp only [F, L, abs_of_neg hn, max_eq_left hd, mul_comm]
  have iL : Integrable L := by
    convert (imom 2).add ((ix.const_mul (2 * a)).add (ie.const_mul (a ^ 2))) using 1
    ext x
    simp only [L, Pi.add_apply]
    ring
  have hset : {x : ℝ | a < |x|} = Set.Ioi a ∪ Set.Iio (-a) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hd : Disjoint (Set.Ioi a) (Set.Iio (-a)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change a < x at hx
    change x < -a at hy
    linarith
  have hsymm (f g : ℝ → ℝ) (hf : ∀ x, f (-x) = g x) :
      (∫ x in Set.Iio (-a), f x) = ∫ x in Set.Ioi a, g x := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall hf)
  have hrest : (∫ x in {x : ℝ | a < |x|}, F x) = ∫ x, F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change ¬ a < |x| at hx
    simp [F, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  have hF : (∫ x, F x) = 2 * ∫ x in Set.Ioi a, R x := by
    rw [← hrest, hset, setIntegral_union hd measurableSet_Iio
      (ir.integrableOn.congr_fun (fun x hx => (fR hx).symm) measurableSet_Ioi)
      (iL.integrableOn.congr_fun (fun x hx => (fL hx).symm) measurableSet_Iio),
      setIntegral_congr_fun measurableSet_Ioi fR, setIntegral_congr_fun measurableSet_Iio fL,
      hsymm L R (fun x => by simp only [L, R, neg_neg, ep]), two_mul]
  have hE : (∫ x in {x : ℝ | a < |x|}, e x) = 2 * ∫ x in Set.Ioi a, e x := by
    rw [hset, setIntegral_union hd measurableSet_Iio ie.integrableOn ie.integrableOn,
      hsymm e e ep, two_mul]
  change (∫ x, F x) < _
  rw [hF, hE]
  exact mul_lt_mul_of_pos_left hhalf (by norm_num)
  /- @proof-region region.target-node.session.a33f6bbafbef609d end -/

end

end Statlib.Imported

