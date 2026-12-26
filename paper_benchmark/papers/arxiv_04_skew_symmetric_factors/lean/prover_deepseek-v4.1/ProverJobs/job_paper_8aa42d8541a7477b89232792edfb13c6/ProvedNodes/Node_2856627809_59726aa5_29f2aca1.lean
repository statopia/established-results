import Lean
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Vocabulary
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Base

namespace PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false in
theorem semicircle_stieltjes_bound_lip_59726aa5 : ∀ (K : Set ℂ) (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    (hK_subset : K ⊆
      ((fun x : ℝ => ((x : ℝ) : ℂ)) '' Set.Icc (-2 : ℝ) (2 : ℝ))ᶜ),
    let dK : ℝ :=
      sInf {d : ℝ |
        ∃ z ∈ K, ∃ x ∈ Set.Icc (-2 : ℝ) (2 : ℝ), d = dist z ((x : ℝ) : ℂ)}
    0 < dK ∧
    (∀ z ∈ K, ‖semicircleStieltjes z‖ ≤ (1 : ℝ) / dK) ∧
    (∀ z ∈ K, ∀ w ∈ K,
      ‖semicircleStieltjes z - semicircleStieltjes w‖ ≤ ‖z - w‖ / dK ^ 2) := by
  /- @proof-region region.target-node.session.a8fa95f71574516b begin -/
  intro K hK_nonempty hK_compact hK_subset
  let dK : ℝ :=
    sInf {d : ℝ |
      ∃ z ∈ K, ∃ x ∈ Set.Icc (-2 : ℝ) (2 : ℝ), d = dist z ((x : ℝ) : ℂ)}
  change 0 < dK ∧
    (∀ z ∈ K, ‖semicircleStieltjes z‖ ≤ (1 : ℝ) / dK) ∧
    (∀ z ∈ K, ∀ w ∈ K,
      ‖semicircleStieltjes z - semicircleStieltjes w‖ ≤ ‖z - w‖ / dK ^ 2)
  let S : Set ℝ :=
    {d : ℝ |
      ∃ z ∈ K, ∃ x ∈ Set.Icc (-2 : ℝ) (2 : ℝ), d = dist z ((x : ℝ) : ℂ)}
  have hS_compact : IsCompact S := by
    have hprod : IsCompact (K ×ˢ Set.Icc (-2 : ℝ) (2 : ℝ)) :=
      hK_compact.prod isCompact_Icc
    have hcont : Continuous (fun p : ℂ × ℝ => dist p.1 ((p.2 : ℝ) : ℂ)) := by
      fun_prop
    convert hprod.image hcont using 1
    ext d
    simp only [S, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨z, hz, x, ⟨hx1, hx2⟩, h⟩
      exact ⟨z, x, ⟨hz, hx1, hx2⟩, h.symm⟩
    · rintro ⟨z, x, ⟨hz, hx1, hx2⟩, h⟩
      exact ⟨z, hz, x, ⟨hx1, hx2⟩, h.symm⟩
  have hS_nonempty : S.Nonempty := by
    obtain ⟨z, hz⟩ := hK_nonempty
    exact ⟨dist z (((0 : ℝ) : ℂ)), z, hz, 0, by norm_num, rfl⟩
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro d ⟨z, hz, x, hx, rfl⟩
    exact dist_nonneg
  have hdK_mem : dK ∈ S := hS_compact.sInf_mem hS_nonempty
  have hdK_pos : 0 < dK := by
    obtain ⟨z, hzK, x, hxI, hd_eq⟩ := hdK_mem
    have hd_nonneg : 0 ≤ dK := by
      rw [hd_eq]
      exact dist_nonneg
    rcases eq_or_lt_of_le hd_nonneg with h0 | hpos
    · exfalso
      have hdist0 : dist z ((x : ℝ) : ℂ) = 0 := by
        rw [← hd_eq, ← h0]
      have hzx : z = ((x : ℝ) : ℂ) := dist_eq_zero.mp hdist0
      exact (hK_subset hzK) ⟨x, hxI, hzx.symm⟩
    · exact hpos
  have hμ_support :
      ∀ᵐ x : ℝ ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure),
        x ∈ Set.Icc (-2 : ℝ) 2 := by
    unfold _root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    rw [MeasureTheory.ae_withDensity_iff]
    · filter_upwards with x hx
      by_contra hxI
      apply hx
      have hxI' : ¬ (-2 ≤ x ∧ x ≤ 2) := by simpa [Set.mem_Icc] using hxI
      unfold _root_.Statlib.RandomMatrix.Vocabulary.semicircleDensity
      simp [hxI']
    · unfold _root_.Statlib.RandomMatrix.Vocabulary.semicircleDensity
      refine ENNReal.measurable_ofReal.comp ?_
      refine Measurable.ite measurableSet_Icc ?_ measurable_const
      have hcont : Continuous (fun x : ℝ => Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
        fun_prop
      exact hcont.measurable
  haveI : IsProbabilityMeasure
      (_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hdK_le_dist (z : ℂ) (hz : z ∈ K) (x : ℝ)
      (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
      dK ≤ dist z ((x : ℝ) : ℂ) :=
    csInf_le hS_bddBelow ⟨z, hz, x, hx, rfl⟩
  have h_meas (z : ℂ) :
      Measurable (fun x : ℝ => (((x : ℝ) : ℂ) - z)⁻¹) :=
    (Complex.measurable_ofReal.sub
      (measurable_const : Measurable (fun _ : ℝ => z))).inv
  have h_inv_bound (z : ℂ) (hz : z ∈ K) :
      ∀ᵐ x : ℝ ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure),
        ‖(((x : ℝ) : ℂ) - z)⁻¹‖ ≤ (1 : ℝ) / dK := by
    filter_upwards [hμ_support] with x hx
    have hdist := hdK_le_dist z hz x hx
    have hnorm_ge : dK ≤ ‖((x : ℝ) : ℂ) - z‖ :=
      calc
        dK ≤ dist z ((x : ℝ) : ℂ) := hdist
        _ = ‖z - ((x : ℝ) : ℂ)‖ := dist_eq_norm z _
        _ = ‖((x : ℝ) : ℂ) - z‖ := norm_sub_rev _ _
    have hnorm_pos : 0 < ‖((x : ℝ) : ℂ) - z‖ :=
      lt_of_lt_of_le hdK_pos hnorm_ge
    rw [norm_inv]
    calc
      (‖((x : ℝ) : ℂ) - z‖)⁻¹ ≤ dK⁻¹ :=
        (inv_le_inv₀ hnorm_pos hdK_pos).mpr hnorm_ge
      _ = (1 : ℝ) / dK := by rw [one_div]
  have h_integrable (z : ℂ) (hz : z ∈ K) :
      Integrable (fun x : ℝ => (((x : ℝ) : ℂ) - z)⁻¹)
        (_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) :=
    MeasureTheory.Integrable.of_bound (h_meas z).aestronglyMeasurable
      ((1 : ℝ) / dK) (h_inv_bound z hz)
  refine ⟨hdK_pos, ?_, ?_⟩
  · intro z hz
    calc
      ‖semicircleStieltjes z‖
          ≤ ∫ x : ℝ, ‖(((x : ℝ) : ℂ) - z)⁻¹‖
              ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
            simpa [semicircleStieltjes] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun x : ℝ => (((x : ℝ) : ℂ) - z)⁻¹)
                (μ := _root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
      _ ≤ ∫ x : ℝ, (1 : ℝ) / dK
              ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
            exact MeasureTheory.integral_mono_ae (h_integrable z hz).norm
              (integrable_const _) (h_inv_bound z hz)
      _ = (1 : ℝ) / dK := by
            rw [MeasureTheory.integral_const]
            simp
  · intro z hz w hw
    have hdiff_integral :
        semicircleStieltjes z - semicircleStieltjes w =
          ∫ x : ℝ,
            ((((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹)
            ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
      simpa only [semicircleStieltjes] using
        (MeasureTheory.integral_sub (h_integrable z hz) (h_integrable w hw)).symm
    have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
        ‖(((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹‖ ≤
          ‖z - w‖ / dK ^ 2 := by
      have hznorm_ge : dK ≤ ‖((x : ℝ) : ℂ) - z‖ := by
        calc
          dK ≤ dist z ((x : ℝ) : ℂ) := hdK_le_dist z hz x hx
          _ = ‖z - ((x : ℝ) : ℂ)‖ := dist_eq_norm z _
          _ = ‖((x : ℝ) : ℂ) - z‖ := norm_sub_rev _ _
      have hwnorm_ge : dK ≤ ‖((x : ℝ) : ℂ) - w‖ := by
        calc
          dK ≤ dist w ((x : ℝ) : ℂ) := hdK_le_dist w hw x hx
          _ = ‖w - ((x : ℝ) : ℂ)‖ := dist_eq_norm w _
          _ = ‖((x : ℝ) : ℂ) - w‖ := norm_sub_rev _ _
      have hznorm_pos : 0 < ‖((x : ℝ) : ℂ) - z‖ :=
        lt_of_lt_of_le hdK_pos hznorm_ge
      have hwnorm_pos : 0 < ‖((x : ℝ) : ℂ) - w‖ :=
        lt_of_lt_of_le hdK_pos hwnorm_ge
      have hz_ne : ((x : ℝ) : ℂ) - z ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt hznorm_pos)
      have hw_ne : ((x : ℝ) : ℂ) - w ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt hwnorm_pos)
      have hident :
          (((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹ =
            (z - w) * ((((x : ℝ) : ℂ) - z)⁻¹) *
              ((((x : ℝ) : ℂ) - w)⁻¹) := by
        field_simp [hz_ne, hw_ne]
        ring
      have hz_inv_le :
          ‖((((x : ℝ) : ℂ) - z)⁻¹)‖ ≤ (1 : ℝ) / dK := by
        rw [norm_inv]
        calc
          (‖((x : ℝ) : ℂ) - z‖)⁻¹ ≤ dK⁻¹ :=
            (inv_le_inv₀ hznorm_pos hdK_pos).mpr hznorm_ge
          _ = (1 : ℝ) / dK := by rw [one_div]
      have hw_inv_le :
          ‖((((x : ℝ) : ℂ) - w)⁻¹)‖ ≤ (1 : ℝ) / dK := by
        rw [norm_inv]
        calc
          (‖((x : ℝ) : ℂ) - w‖)⁻¹ ≤ dK⁻¹ :=
            (inv_le_inv₀ hwnorm_pos hdK_pos).mpr hwnorm_ge
          _ = (1 : ℝ) / dK := by rw [one_div]
      have hdiv_nonneg : 0 ≤ (1 : ℝ) / dK :=
        div_nonneg zero_le_one (le_of_lt hdK_pos)
      calc
        ‖(((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹‖
            = ‖(z - w) * ((((x : ℝ) : ℂ) - z)⁻¹) *
                ((((x : ℝ) : ℂ) - w)⁻¹)‖ := by rw [hident]
        _ = ‖z - w‖ * ‖((((x : ℝ) : ℂ) - z)⁻¹)‖ *
              ‖((((x : ℝ) : ℂ) - w)⁻¹)‖ := by
              simp only [norm_mul]
        _ = ‖z - w‖ * (‖((((x : ℝ) : ℂ) - z)⁻¹)‖ *
              ‖((((x : ℝ) : ℂ) - w)⁻¹)‖) := by ring
        _ ≤ ‖z - w‖ * (((1 : ℝ) / dK) * ((1 : ℝ) / dK)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hz_inv_le hw_inv_le (norm_nonneg _) hdiv_nonneg)
                (norm_nonneg _)
        _ = ‖z - w‖ / dK ^ 2 := by
              field_simp [ne_of_gt hdK_pos]
    have hpoint_ae :
        ∀ᵐ x : ℝ ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure),
          ‖(((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹‖ ≤
            ‖z - w‖ / dK ^ 2 := by
      filter_upwards [hμ_support] with x hx
      exact hpoint x hx
    calc
      ‖semicircleStieltjes z - semicircleStieltjes w‖
          = ‖∫ x : ℝ,
              ((((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹)
              ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure)‖ := by
            rw [hdiff_integral]
      _ ≤ ∫ x : ℝ,
            ‖(((x : ℝ) : ℂ) - z)⁻¹ - (((x : ℝ) : ℂ) - w)⁻¹‖
            ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ‖z - w‖ / dK ^ 2
            ∂(_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
            exact MeasureTheory.integral_mono_ae
              ((h_integrable z hz).sub (h_integrable w hw)).norm
              (integrable_const _) hpoint_ae
      _ = ‖z - w‖ / dK ^ 2 := by
            rw [MeasureTheory.integral_const]
            simp
  /- @proof-region region.target-node.session.a8fa95f71574516b end -/

end Statlib.Imported

