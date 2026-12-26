import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_895173050_d129a517_6b5a0fa5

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
theorem semicircle_stieltjes_properties_bacc96e2 : (∀ z : ℂ, 0 < z.im →
      let m : ℂ :=
        ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
      m + m⁻¹ + z = 0 ∧ 0 < m.im) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ z : ℂ, 0 < z.im → z.im ≤ (19 : ℝ) / 2 → |z.re| ≤ (19 : ℝ) / 2 →
        let m : ℂ :=
          ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
        c ≤ ‖m‖ ∧ ‖m‖ ≤ C ∧ 0 < m.im ∧ m.im ≤ C) := by
  /- @proof-region region.target-node.session.8f53746f1b504896 begin -/
  have hhp : ∀ z : ℂ, 0 < z.im →
      (let m : ℂ :=
        ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
      m + m⁻¹ + z = 0 ∧ 0 < m.im) := by
    intro z hz
    have h := semicircle_stieltjes_upper_half_plane_d129a517 ⟨z, hz⟩
    simpa [Statlib.RandomMatrix.Vocabulary.stieltjesTransform] using h
  constructor
  · exact hhp
  · refine ⟨(1 : ℝ) / 20, 20, by norm_num, by norm_num, ?_⟩
    intro z hz hzim hzre
    set m : ℂ :=
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure with hm
    have hz_norm_le : ‖z‖ ≤ 19 := by
      have hre' : |z.re| ≤ (19 : ℝ) / 2 := hzre
      have him' : |z.im| ≤ (19 : ℝ) / 2 := by
        rw [abs_of_pos hz]
        exact hzim
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ (19 : ℝ) / 2 + (19 : ℝ) / 2 := add_le_add hre' him'
        _ = 19 := by norm_num
    have hmain := hhp z hz
    have hmeq : m + m⁻¹ + z = 0 := by simpa [hm] using hmain.1
    have hmim : 0 < m.im := by simpa [hm] using hmain.2
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0] at hmim
      simpa using hmim
    have hm_norm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    have hsum : m + m⁻¹ = -z := by linear_combination hmeq
    have hsum_norm : ‖m + m⁻¹‖ ≤ 19 := by
      rw [hsum, norm_neg]
      exact hz_norm_le
    have hup : ‖m‖ ≤ 20 := by
      by_cases hle : ‖m‖ ≤ 1
      · linarith
      · have hgt : 1 < ‖m‖ := lt_of_not_ge hle
        have hdecomp : m = (m + m⁻¹) - m⁻¹ := by ring
        calc
          ‖m‖ = ‖(m + m⁻¹) - m⁻¹‖ := congrArg norm hdecomp
          _ ≤ ‖m + m⁻¹‖ + ‖m⁻¹‖ := norm_sub_le _ _
          _ = ‖m + m⁻¹‖ + ‖m‖⁻¹ := by rw [norm_inv]
          _ ≤ 19 + 1 := add_le_add hsum_norm (inv_le_one_of_one_le₀ hgt.le)
          _ = 20 := by norm_num
    have hlow : (1 : ℝ) / 20 ≤ ‖m‖ := by
      by_contra hnot
      have hlt : ‖m‖ < 1 / 20 := lt_of_not_ge hnot
      have htri : ‖m‖⁻¹ - ‖m‖ ≤ 19 := by
        have h₁ : ‖m⁻¹‖ ≤ ‖m + m⁻¹‖ + ‖m‖ := by
          calc
            ‖m⁻¹‖ = ‖(m + m⁻¹) + (-m)‖ := by
              congr 1
              ring
            _ ≤ ‖m + m⁻¹‖ + ‖-m‖ := norm_add_le _ _
            _ = ‖m + m⁻¹‖ + ‖m‖ := by rw [norm_neg]
        have h₂ : ‖m + m⁻¹‖ + ‖m‖ ≤ 19 + ‖m‖ := by linarith [hsum_norm]
        rw [norm_inv] at h₁
        linarith
      have hmul := mul_le_mul_of_nonneg_right htri hm_norm_pos.le
      have hrewrite : (‖m‖⁻¹ - ‖m‖) * ‖m‖ = 1 - ‖m‖ * ‖m‖ := by
        field_simp [ne_of_gt hm_norm_pos]
      rw [hrewrite] at hmul
      have hpoly : 1 ≤ 19 * ‖m‖ + ‖m‖ * ‖m‖ := by linarith
      have hlt1 : ‖m‖ < 1 := by linarith
      have htsq : ‖m‖ * ‖m‖ < ‖m‖ := by
        calc
          ‖m‖ * ‖m‖ < ‖m‖ * 1 := mul_lt_mul_of_pos_left hlt1 hm_norm_pos
          _ = ‖m‖ := mul_one ‖m‖
      have hlt20 : 20 * ‖m‖ < 1 := by linarith
      linarith
    refine ⟨hlow, hup, hmim, ?_⟩
    exact le_trans (Complex.im_le_norm m) hup
  /- @proof-region region.target-node.session.8f53746f1b504896 end -/

end Statlib.Imported

