import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1589924602_bacc96e2_cce36335

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem principal_root_eq_semicircle_stieltjes_f6f7b869 : ∀ (w : ℂ) (hw_re : (0 : ℝ) ≤ w.re) (hw_im : (0 : ℝ) < w.im),
    let m : ℂ :=
      ∫ t : ℝ, ((t : ℂ) - w)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let r : ℂ := (-w + Complex.sqrt (w ^ 2 - (4 : ℂ))) / (2 : ℂ)
    r = m ∧ 0 < r.im := by
  /- @proof-region region.target-node.session.e60796866443e417 begin -/
  intro w hw_re hw_im
  dsimp only
  set m : ℂ :=
    ∫ t : ℝ, ((t : ℂ) - w)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure with hm_def
  set a : ℂ := w ^ 2 - (4 : ℂ) with ha_def
  set s : ℂ := Complex.sqrt a with hs_def
  set r : ℂ := (-w + s) / (2 : ℂ) with hr_def
  have hprop : m + m⁻¹ + w = 0 ∧ 0 < m.im := by
    simpa only [hm_def] using semicircle_stieltjes_properties_bacc96e2.1 w hw_im
  have hm_ne : m ≠ 0 := by
    intro hm
    have hzero : m.im = 0 := by simp [hm]
    linarith [hprop.2, hzero]
  have hroot_m : m ^ 2 + w * m + 1 = 0 := by
    have h := hprop.1
    field_simp [hm_ne] at h
    ring_nf at h ⊢
    exact h
  let E : ℝ := w.re
  let η : ℝ := w.im
  have hE_nonneg : 0 ≤ E := by simpa [E] using hw_re
  have hη_pos : 0 < η := by simpa [η] using hw_im
  have ha_im_nonneg : 0 ≤ a.im := by
    rw [ha_def]
    simp [pow_two, Complex.mul_im, E, η]
    nlinarith [mul_nonneg hE_nonneg (le_of_lt hη_pos), hE_nonneg, hη_pos]
  have ha_re : a.re = E ^ 2 - η ^ 2 - 4 := by
    rw [ha_def]
    simp [pow_two, Complex.mul_re, E, η]
  have ha_im : a.im = 2 * E * η := by
    rw [ha_def]
    simp [pow_two, Complex.mul_im, E, η]
    ring
  have hre_abs := abs_le.mp (Complex.abs_re_le_norm a)
  have hu_arg_nonneg : 0 ≤ (‖a‖ + a.re) / 2 := by linarith [hre_abs.1]
  have hv_arg_nonneg : 0 ≤ (‖a‖ - a.re) / 2 := by linarith [hre_abs.2]
  let u : ℝ := Real.sqrt ((‖a‖ + a.re) / 2)
  let v : ℝ := Real.sqrt ((‖a‖ - a.re) / 2)
  have hu_nonneg : 0 ≤ u := by dsimp [u]; exact Real.sqrt_nonneg _
  have hv_nonneg : 0 ≤ v := by dsimp [v]; exact Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = (‖a‖ + a.re) / 2 := by
    dsimp [u]
    exact Real.sq_sqrt hu_arg_nonneg
  have hv_sq : v ^ 2 = (‖a‖ - a.re) / 2 := by
    dsimp [v]
    exact Real.sq_sqrt hv_arg_nonneg
  have hs_eq : s = (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [hs_def, Complex.sqrt_eq_real_add_ite]
    simp only [ha_im_nonneg, if_true, one_mul]
    dsimp [u, v]
  have hs_im : s.im = v := by
    rw [hs_eq]
    simp
  have hnorm_sq_eq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have huv_sq : (2 * u * v) ^ 2 = a.im ^ 2 := by
    have hprod : u ^ 2 * v ^ 2 = a.im ^ 2 / 4 := by
      rw [hu_sq, hv_sq]
      have h : ((‖a‖ + a.re) / 2) * ((‖a‖ - a.re) / 2) =
          (‖a‖ ^ 2 - a.re ^ 2) / 4 := by ring
      rw [h, hnorm_sq_eq]
      ring
    calc
      (2 * u * v) ^ 2 = 4 * (u ^ 2 * v ^ 2) := by ring
      _ = 4 * (a.im ^ 2 / 4) := by rw [hprod]
      _ = a.im ^ 2 := by ring
  have huv_nonneg : 0 ≤ 2 * u * v := by
    nlinarith [mul_nonneg hu_nonneg hv_nonneg]
  have h2uv : 2 * u * v = a.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with h | h
    · exact h
    · nlinarith [h, huv_nonneg, ha_im_nonneg]
  have hreal : u ^ 2 - v ^ 2 = a.re := by
    rw [hu_sq, hv_sq]
    ring
  have hs_sq : s ^ 2 = a := by
    rw [hs_eq]
    have hformula :
        ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2 =
          ((u ^ 2 - v ^ 2 : ℝ) : ℂ) + ((2 * u * v : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hformula, hreal, h2uv]
    apply Complex.ext <;> simp
  have hs_sq_w : s ^ 2 = w ^ 2 - (4 : ℂ) := by
    simpa only [ha_def] using hs_sq
  have hroot_r : r ^ 2 + w * r + 1 = 0 := by
    rw [hr_def]
    have hcalc : ((-w + s) / (2 : ℂ)) ^ 2 + w * ((-w + s) / (2 : ℂ)) + 1 =
        (s ^ 2 - w ^ 2 + 4) / 4 := by ring
    rw [hcalc, hs_sq_w]
    ring
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
  let B : ℝ := E ^ 2 + η ^ 2 - 4
  have hB_eq : B = a.re + 2 * η ^ 2 := by
    dsimp [B]
    rw [ha_re]
    ring
  have hnorm_sq_B : ‖a‖ ^ 2 = B ^ 2 + 16 * η ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ha_re, ha_im]
    dsimp [B]
    ring
  have hB_lt_norm : B < ‖a‖ := by
    by_cases hBneg : B < 0
    · linarith [norm_nonneg a]
    · have hBnonneg : 0 ≤ B := le_of_not_gt hBneg
      have hsq_gt : B ^ 2 < ‖a‖ ^ 2 := by
        rw [hnorm_sq_B]
        nlinarith
      nlinarith [sq_nonneg (‖a‖ - B), hsq_gt, norm_nonneg a, hBnonneg]
  have h2eta_lt : 2 * η ^ 2 < ‖a‖ - a.re := by
    linarith [hB_lt_norm, hB_eq]
  have hv_sq_gt : η ^ 2 < v ^ 2 := by
    rw [hv_sq]
    linarith [h2eta_lt]
  have hv_gt_eta : η < v := by
    by_contra hnot
    have hv_le : v ≤ η := le_of_not_gt hnot
    have hprod : 0 ≤ (η - v) * (η + v) :=
      mul_nonneg (sub_nonneg.mpr hv_le) (by linarith [hv_nonneg, hη_pos])
    nlinarith [hprod, hv_sq_gt]
  have hr_im_eq : r.im = (v - η) / 2 := by
    rw [hr_def]
    simp [Complex.sub_im, Complex.div_im, Complex.normSq_apply, hs_im, E, η]
    ring
  have hr_im : 0 < r.im := by
    rw [hr_im_eq]
    linarith [hv_gt_eta]
  have hrm : r = m := by
    have hdiff : (m - r) * (m + r + w) = 0 := by
      linear_combination hroot_m - hroot_r
    have hsum_ne : m + r + w ≠ 0 := by
      intro hzero
      have him : (m + r + w).im = 0 := by simp [hzero]
      simp only [Complex.add_im] at him
      linarith [hprop.2, hr_im, hw_im]
    rcases mul_eq_zero.mp hdiff with hleft | hright
    · exact (sub_eq_zero.mp hleft).symm
    · exact False.elim (hsum_ne hright)
  exact ⟨hrm, by simpa [hrm] using hprop.2⟩
  /- @proof-region region.target-node.session.e60796866443e417 end -/

end Statlib.Imported

