import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Vocabulary
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base

import Mathlib.Probability.Distributions.Gaussian.Real
import Statlib.StatFoundation.RandomVariable.Gaussian.LogSobolev
import Statlib.StatFoundation.Statistics.Asymptotic.LAN

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_252045245_1532614a : ∀ (d : ℕ) (hd : 0 < d),
    let gauss : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      (∫ z, yurinskiiNormP p z ∂gauss) ≤ yurinskiiPsi p d) ∧
    (∫ z, yurinskiiNormP ⊤ z ∂gauss) ≤ yurinskiiPsi ⊤ d := by
  /- @proof-region region.external.3cec0d8eb214daa28c5394a2767ef106 begin -/
  intro d hd
  dsimp only
  let ν : Measure ℝ := gaussianReal 0 1
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => ν)
  change (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      (∫ z, yurinskiiNormP p z ∂μ) ≤ yurinskiiPsi p d) ∧
    (∫ z, yurinskiiNormP ⊤ z ∂μ) ≤ yurinskiiPsi ⊤ d
  have hscalarInt (q : ℝ) (hq : 0 ≤ q) : Integrable (fun x : ℝ => |x| ^ q) ν := by
    let q' : NNReal := ⟨q, hq⟩
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) q').integrable_norm_rpow'
    change Integrable (fun x : ℝ => ‖x‖ ^ q) ν at h
    simpa only [Real.norm_eq_abs] using h
  have hcoord (j : Fin d) : MeasurePreserving (fun z : Fin d → ℝ => z j) μ ν :=
    measurePreserving_eval (fun _ : Fin d => ν) j
  have hcoordInt (j : Fin d) {f : ℝ → ℝ} (hf : Integrable f ν) :
      Integrable (fun z => f (z j)) μ :=
    ((hcoord j).integrable_comp hf.aestronglyMeasurable).2 hf
  have hcoordEq (j : Fin d) {f : ℝ → ℝ} (hf : Integrable f ν) :
      (∫ z, f (z j) ∂μ) = ∫ x, f x ∂ν := by
    have he := (hcoord j).map_eq
    have hm : AEStronglyMeasurable f (Measure.map (fun z : Fin d → ℝ => z j) μ) := by
      rw [he]
      exact hf.aestronglyMeasurable
    rw [← integral_map (hcoord j).measurable.aemeasurable hm, he]
  let M : ℝ → ℝ := fun q => ∫ x : ℝ, |x| ^ q ∂ν
  have hM2 : M 2 = 1 := by
    have hv := ProbabilityTheory.variance_of_integral_eq_zero
      (X := id) (μ := ν) measurable_id.aemeasurable
      (ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1))
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
    change Var[id; ν] = ((1 : NNReal) : ℝ) at hvar
    have hpow (x : ℝ) : |x| ^ (2 : ℝ) = (id x) ^ (2 : ℕ) := by
      norm_num [sq_abs]
    change (∫ x : ℝ, |x| ^ (2 : ℝ) ∂ν) = 1
    simp_rw [hpow]
    rw [← hv, hvar]
    norm_cast
  have hMsmall (q : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2) : M q ≤ 1 := by
    have h0 : 0 ≤ q / 2 := by positivity
    have h1 : q / 2 ≤ 1 := by linarith
    have he (x : ℝ) : (|x| ^ (2 : ℝ)) ^ (q / 2) = |x| ^ q := by
      rw [← Real.rpow_mul (abs_nonneg x)]
      congr 1
      ring
    have hi : Integrable ((fun x : ℝ => x ^ (q / 2)) ∘ fun x : ℝ => |x| ^ (2 : ℝ)) ν := by
      change Integrable (fun x : ℝ => (|x| ^ (2 : ℝ)) ^ (q / 2)) ν
      simp_rw [he]
      exact hscalarInt q hq
    have hj := (Real.concaveOn_rpow h0 h1).le_map_integral
      (continuousOn_id.rpow_const fun _ _ => Or.inr h0) isClosed_Ici
      (Filter.Eventually.of_forall fun x : ℝ => show 0 ≤ |x| ^ (2 : ℝ) by positivity)
      (hscalarInt 2 (by norm_num)) hi
    simp_rw [he] at hj
    change M q ≤ (M 2) ^ (q / 2) at hj
    simpa only [hM2, Real.one_rpow] using hj
  have hMrec (q : ℝ) (hq : 0 ≤ q) : M (q + 2) = (q + 1) * M q := by
    let c : ℝ := (√(2 * Real.pi))⁻¹
    have hpdf (x : ℝ) : gaussianPDFReal 0 1 x = c * Real.exp (-(1 / 2) * x ^ 2) := by
      unfold gaussianPDFReal c
      norm_num
      left
      ring
    have hformula (r : ℝ) (hr : 0 ≤ r) : M r =
        c * (1 / 2 : ℝ) ^ (-(r + 1) / 2) * Real.Gamma ((r + 1) / 2) := by
      let F : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * |x| ^ r
      have hFi : Integrable F volume := by
        have hi := hscalarInt r hr
        change Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) at hi
        rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)] at hi
        have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top (x := x))).1 hi
        simpa only [toReal_gaussianPDF, F, mul_comm] using h
      have hsym (x : ℝ) : F (-x) = F x := by
        simp only [F, hpdf, neg_sq, abs_neg]
      have hhalf : (∫ x in Set.Iic (0 : ℝ), F x) = ∫ x in Set.Ioi (0 : ℝ), F x := by
        simpa only [hsym, neg_zero] using (integral_comp_neg_Iic (0 : ℝ) F)
      have hJ : (∫ x in Set.Ioi (0 : ℝ), F x) =
          c * ((1 / 2 : ℝ) ^ (-(r + 1) / 2) * (1 / 2) * Real.Gamma ((r + 1) / 2)) := by
        calc
          _ = ∫ x in Set.Ioi (0 : ℝ), c * (x ^ r * Real.exp (-(1 / 2) * x ^ (2 : ℝ))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            have hx' : 0 < x := hx
            simp only [F, hpdf, abs_of_pos hx', Real.rpow_two]
            ring
          _ = _ := by
            rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
              (by linarith : -1 < r) (by norm_num : (0 : ℝ) < 1 / 2)]
      change (∫ x : ℝ, |x| ^ r ∂gaussianReal 0 1) = _
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
      change (∫ x, F x) = _
      rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hFi, Set.compl_Ioi,
        hhalf, hJ]
      ring
    rw [hformula _ (by linarith : 0 ≤ q + 2), hformula q hq,
      show (q + 2 + 1) / 2 = (q + 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith : (q + 1) / 2 ≠ 0),
      show -(q + 2 + 1) / 2 = -(q + 1) / 2 + (-1) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_neg_one]
    ring
  have hscalar (q : ℝ) (hq : 1 ≤ q) : M q ≤ q ^ (q / 2) := by
    have hb (n : ℕ) : ∀ r : ℝ, 0 ≤ r → r ≤ 2 * (n : ℝ) → M r ≤ (max 1 r) ^ (r / 2) := by
      induction n with
      | zero =>
        intro r hr hb
        exact (hMsmall r hr (by simpa using hb.trans (by norm_num : 2 * ((0 : ℕ) : ℝ) ≤ 2))).trans
          (by simpa using (Real.rpow_le_rpow_of_exponent_le (x := max 1 r) (le_max_left _ _)
            (show (0 : ℝ) ≤ r / 2 by positivity)))
      | succ n ih =>
        intro r hr hb
        by_cases hs : r ≤ 2
        · exact (hMsmall r hr hs).trans
            (by simpa using (Real.rpow_le_rpow_of_exponent_le (x := max 1 r) (le_max_left _ _)
              (show (0 : ℝ) ≤ r / 2 by positivity)))
        · have hr1 : 1 ≤ r := by linarith
          have hsub : 0 ≤ r - 2 := by linarith
          have hsub' : r - 2 ≤ 2 * (n : ℝ) := by push_cast at hb; linarith
          have hm : M (r - 2) ≤ r ^ ((r - 2) / 2) :=
            (ih _ hsub hsub').trans (Real.rpow_le_rpow (by positivity) (max_le hr1 (by linarith)) (by positivity))
          have he := hMrec (r - 2) hsub
          rw [show r - 2 + 2 = r by ring, show r - 2 + 1 = r - 1 by ring] at he
          rw [max_eq_right hr1, he]
          calc
            _ ≤ (r - 1) * r ^ ((r - 2) / 2) := mul_le_mul_of_nonneg_left hm (by linarith)
            _ ≤ r * r ^ ((r - 2) / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = _ := by
              rw [show r / 2 = 1 + (r - 2) / 2 by ring, Real.rpow_add (by linarith : 0 < r), Real.rpow_one]
    obtain ⟨n, hn⟩ := exists_nat_ge q
    have h := hb n q (by linarith) (by linarith [show (0 : ℝ) ≤ n by positivity])
    simpa only [max_eq_right hq] using h
  constructor
  · intro p hp hpt
    have hp' : 1 ≤ p.toReal := by
      exact_mod_cast ENNReal.toReal_mono hpt.ne hp
    let q := p.toReal
    have hq : 1 ≤ q := hp'
    have hq0 : 0 ≤ q := by linarith
    have hr0 : 0 ≤ 1 / q := by positivity
    have hr1 : 1 / q ≤ 1 := (div_le_iff₀ (by linarith : 0 < q)).2 (by simpa using hq)
    let S : (Fin d → ℝ) → ℝ := fun z => ∑ j : Fin d, |z j| ^ q
    have hS0 (z : Fin d → ℝ) : 0 ≤ S z := Finset.sum_nonneg fun j _ => by positivity
    have hSI : Integrable S μ := integrable_finset_sum _ fun j _ => hcoordInt j (hscalarInt q hq0)
    have hpowI : Integrable (fun z => S z ^ (1 / q)) μ := by
      have hcont : Continuous fun x : ℝ => x ^ (1 / q) :=
        continuous_id.rpow_const fun _ => Or.inr hr0
      refine (hSI.add (integrable_const 1)).mono' (hcont.comp_aestronglyMeasurable hSI.aestronglyMeasurable) ?_
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hS0 z) _)]
      change S z ^ (1 / q) ≤ S z + 1
      by_cases hz : S z ≤ 1
      · linarith [Real.rpow_le_one (hS0 z) hz hr0, hS0 z]
      · linarith [Real.rpow_le_self_of_one_le (le_of_not_ge hz) hr1]
    have hSbound : (∫ z, S z ∂μ) ≤ (d : ℝ) * q ^ (q / 2) := by
      change (∫ z, ∑ j : Fin d, |z j| ^ q ∂μ) ≤ _
      rw [integral_finset_sum _ (fun j _ => hcoordInt j (hscalarInt q hq0))]
      simp_rw [hcoordEq _ (hscalarInt q hq0)]
      simpa using mul_le_mul_of_nonneg_left (hscalar q hq) (by positivity : 0 ≤ (d : ℝ))
    have hJ := (Real.concaveOn_rpow hr0 hr1).le_map_integral
      (continuousOn_id.rpow_const fun _ _ => Or.inr hr0) isClosed_Ici
      (Filter.Eventually.of_forall hS0) hSI hpowI
    simp only [yurinskiiNormP, yurinskiiPsi, yurinskiiPhi, if_neg hpt.ne, mul_zero,
      add_zero]
    have hz : (if p < 2 then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
    rw [hz, add_zero]
    change (∫ z, S z ^ (1 / q) ∂μ) ≤ √q * (d : ℝ) ^ (1 / q)
    calc
      _ ≤ (∫ z, S z ∂μ) ^ (1 / q) := hJ
      _ ≤ ((d : ℝ) * q ^ (q / 2)) ^ (1 / q) := by
        exact Real.rpow_le_rpow (integral_nonneg hS0) hSbound hr0
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) (by positivity : 0 ≤ q ^ (q / 2)),
          ← Real.rpow_mul hq0, Real.sqrt_eq_rpow, mul_comm]
        congr 1
        congr 1
        have hqne : q ≠ 0 := by linarith
        field_simp
  · let L := Real.log (2 * (d : ℝ))
    let t := √(2 * L)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hL : 0 < L := Real.log_pos (by linarith)
    have ht : 0 < t := by positivity
    have ht2 : t ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
    have hExpInt (a : ℝ) : Integrable (fun x : ℝ => Real.exp (a * x)) ν := by
      refine (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal
        0 1 |a|).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, ← abs_mul]
      exact le_abs_self _
    let B : (Fin d → ℝ) → ℝ := fun z =>
      ∑ j : Fin d, (Real.exp (t * z j) + Real.exp ((-t) * z j))
    have hBint : Integrable B μ := integrable_finset_sum _ fun j _ =>
      (hcoordInt j (hExpInt t)).add (hcoordInt j (hExpInt (-t)))
    have hB (z : Fin d → ℝ) : Real.exp (t * ‖z‖) ≤ B z := by
      have hBpos : 0 < B z := by
        let j : Fin d := ⟨0, hd⟩
        have hj : Real.exp (t * z j) + Real.exp ((-t) * z j) ≤ B z := by
          exact Finset.single_le_sum (f := fun k : Fin d => Real.exp (t * z k) + Real.exp ((-t) * z k))
            (fun _ _ => by positivity) (Finset.mem_univ j)
        exact lt_of_lt_of_le (by positivity) hj
      rw [← Real.exp_log hBpos, Real.exp_le_exp]
      have hlog0 : 0 ≤ Real.log (B z) := by
        let j : Fin d := ⟨0, hd⟩
        have hj : Real.exp (t * z j) + Real.exp ((-t) * z j) ≤ B z := by
          exact Finset.single_le_sum (f := fun k : Fin d => Real.exp (t * z k) + Real.exp ((-t) * z k))
            (fun _ _ => by positivity) (Finset.mem_univ j)
        rw [← Real.exp_le_exp, Real.exp_zero, Real.exp_log hBpos]
        by_cases hz : 0 ≤ z j
        · have hh : Real.exp 0 ≤ Real.exp (t * z j) := Real.exp_le_exp.mpr (by positivity)
          rw [Real.exp_zero] at hh
          linarith [Real.exp_pos ((-t) * z j)]
        · have hh : Real.exp 0 ≤ Real.exp ((-t) * z j) := Real.exp_le_exp.mpr (by nlinarith)
          rw [Real.exp_zero] at hh
          linarith [Real.exp_pos (t * z j)]
      apply (le_div_iff₀' ht).1
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hlog0 ht.le)).2 fun j => ?_
      rw [Real.norm_eq_abs, le_div_iff₀ ht, mul_comm, ← Real.exp_le_exp, Real.exp_log hBpos]
      have hj : Real.exp (t * z j) + Real.exp ((-t) * z j) ≤ B z := by
        exact Finset.single_le_sum (f := fun k : Fin d => Real.exp (t * z k) + Real.exp ((-t) * z k))
          (fun _ _ => by positivity) (Finset.mem_univ j)
      by_cases hz : 0 ≤ z j
      · rw [abs_of_nonneg hz]
        linarith [Real.exp_pos ((-t) * z j)]
      · rw [abs_of_neg (lt_of_not_ge hz), mul_neg, ← neg_mul]
        linarith [Real.exp_pos (t * z j)]
    have hTI : Integrable (fun z : Fin d → ℝ => t * ‖z‖) μ := by
      refine hBint.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (by linarith [Real.add_one_le_exp (t * ‖z‖)] : t * ‖z‖ ≤ Real.exp (t * ‖z‖)).trans (hB z)
    have hEI : Integrable (fun z : Fin d → ℝ => Real.exp (t * ‖z‖)) μ := by
      refine hBint.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hB z
    have hBI : (∫ z, B z ∂μ) = (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) := by
      have he (a : ℝ) : (∫ x : ℝ, Real.exp (a * x) ∂ν) = Real.exp (a ^ 2 / 2) := by
        simpa using Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp a 1 (by norm_num)
      change (∫ z, ∑ j : Fin d, (Real.exp (t * z j) + Real.exp ((-t) * z j)) ∂μ) = _
      have hterm (j : Fin d) : Integrable (fun z => Real.exp (t * z j) + Real.exp ((-t) * z j)) μ :=
        (hcoordInt j (hExpInt t)).add (hcoordInt j (hExpInt (-t)))
      rw [integral_finset_sum (μ := μ) (f := fun (j : Fin d) (z : Fin d → ℝ) =>
        Real.exp (t * z j) + Real.exp ((-t) * z j)) Finset.univ (fun j _ => hterm j)]
      have hj (j : Fin d) : (∫ z, (Real.exp (t * z j) + Real.exp ((-t) * z j)) ∂μ) =
          Real.exp (t ^ 2 / 2) + Real.exp (t ^ 2 / 2) := by
        rw [integral_add (hcoordInt j (hExpInt t)) (hcoordInt j (hExpInt (-t))),
          hcoordEq j (hExpInt t), hcoordEq j (hExpInt (-t)), he, he, neg_sq]
      simp_rw [hj]
      simp [two_mul, add_mul]
    have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hTI hEI
    have hbound : Real.exp (t * ∫ z : Fin d → ℝ, ‖z‖ ∂μ) ≤ Real.exp (t ^ 2) := by
      rw [← integral_const_mul]
      calc
        _ ≤ ∫ z : Fin d → ℝ, Real.exp (t * ‖z‖) ∂μ := hJ
        _ ≤ ∫ z, B z ∂μ := integral_mono hEI hBint hB
        _ = _ := by
          rw [hBI, ht2, show 2 * L / 2 = L by ring, ← Real.exp_log (by linarith : 0 < 2 * (d : ℝ)),
            ← Real.exp_add]
          congr 1
          change L + L = 2 * L
          ring
    have hb := Real.exp_le_exp.mp hbound
    simp only [yurinskiiNormP, yurinskiiPsi, yurinskiiPhi, add_zero]
    change (∫ z : Fin d → ℝ, ‖z‖ ∂μ) ≤ t
    exact le_of_mul_le_mul_left (by linarith only [hb] : t * (∫ z : Fin d → ℝ, ‖z‖ ∂μ) ≤ t * t) ht
  /- @proof-region region.external.3cec0d8eb214daa28c5394a2767ef106 end -/

end Statlib.Imported

