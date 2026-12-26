import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3187114479_c19911c8_ec54e208

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_cdf_density_integral_identity_2edf5f82 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (x : ℝ) (hx : x ∈ MeasureTheory.Measure.support ν)
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ m (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧
      ∀ q : ℝ → ℝ, Measurable q →
        (∃ C : ℝ, ∀ t : ℝ, |q t| ≤ C) →
        Function.support q ⊆ Set.Ioo (x - ρ) (x + ρ) →
        Integrable q ν ∧
        IntegrableOn
            (fun t : ℝ => q t * derivWithin
              (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t)
            (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ))
            (volume : Measure ℝ) ∧
        (∫ t : ℝ, q t ∂ν) =
          ∫ t in (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ)),
            q t * derivWithin
              (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t := by
  /- @proof-region region.target-node.session.b5a2a3561807eb5d begin -/
  classical
  intro ν instν hF_cont x hx δ hδ m hm h_ord h_smooth
  obtain ⟨ρ, M, hρ0, hρδ, hM0, hW, hμ⟩ :=
    local_support_measure_with_density_deriv_within_c19911c8
      ν x δ m hx hδ hm hF_cont h_ord h_smooth
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let W : Set ℝ := S ∩ Set.Ioo (x - ρ) (x + ρ)
  let g : ℝ → ℝ := fun t => derivWithin F S t
  have hWmeas : MeasurableSet W := by
    dsimp [W, S]
    simpa using (MeasureTheory.Measure.isOpen_compl_support (μ := ν)).measurableSet.compl.inter
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (x - ρ) (x + ρ)))
  let D : Set ℝ := S ∩ Set.Ioo (x - δ) (x + δ)
  have hsubWin : Set.Ioo (x - ρ) (x + ρ) ⊆ Set.Ioo (x - δ) (x + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hρδ]
  have hWD : W ⊆ D := by
    intro t ht
    exact ⟨ht.1, hsubWin ht.2⟩
  let B : Set ℝ := W ∩ (interior S)ᶜ
  have hB_between : ∀ {u v w : ℝ}, u ∈ B → v ∈ B → w ∈ B →
      u < v → v < w → False := by
    intro u v w hu hv hw huv hvw
    have huD : u ∈ D := hWD hu.1
    have hwD : w ∈ D := hWD hw.1
    have hIvD : Set.Icc u w ⊆ D := h_ord.out huD hwD
    have hIvS : Set.Icc u w ⊆ S := fun z hz => (hIvD hz).1
    have hnhds : S ∈ nhds v :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨huv, hvw⟩)
        (fun z hz => hIvS (Set.Ioo_subset_Icc_self hz))
    have hvint : v ∈ interior S := mem_interior_iff_mem_nhds.mpr hnhds
    exact hv.2 hvint
  have no_three : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      a ≠ b → a ≠ c → b ≠ c → False := by
    intro a ha b hb c hc hab hac hbc
    rcases lt_or_gt_of_ne hab with hablt | hbal
    · rcases lt_or_gt_of_ne hac with haclt | hcal
      · rcases lt_or_gt_of_ne hbc with hbclt | hcb
        · exact hB_between ha hb hc hablt hbclt
        · exact hB_between ha hc hb haclt hcb
      · exact hB_between hc ha hb hcal hablt
    · rcases lt_or_gt_of_ne hac with haclt | hcal
      · exact hB_between hb ha hc hbal haclt
      · rcases lt_or_gt_of_ne hbc with hbclt | hcb
        · exact hB_between hb hc ha hbclt hcal
        · exact hB_between hc hb ha hcb hbal
  have hBfin : B.Finite := by
    by_cases h2 : ∃ a b : ℝ, a ∈ B ∧ b ∈ B ∧ a ≠ b
    · obtain ⟨a, b, ha, hb, hab⟩ := h2
      have hsub : B ⊆ ({a, b} : Set ℝ) := by
        intro c hc
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        exact no_three a ha b hb c hc hab (Ne.symm hnot.1) (Ne.symm hnot.2)
      have hfin : ({a, b} : Set ℝ).Finite := (Set.finite_singleton b).insert a
      exact hfin.subset hsub
    · by_cases hne : B.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have hsub : B ⊆ ({a} : Set ℝ) := by
          intro b hb
          by_contra hba
          have hneba : b ≠ a := by simpa using hba
          exact h2 ⟨b, a, hb, ha, hneba⟩
        exact (Set.finite_singleton a).subset hsub
      · exact Set.finite_empty.subset (by
          intro z hz
          exact (hne ⟨z, hz⟩).elim)
  have hBvol : (volume : Measure ℝ) B = 0 := hBfin.measure_zero volume
  have hBmeas : MeasurableSet B := by
    exact hWmeas.inter isOpen_interior.measurableSet.compl
  have hBrestrict : (volume.restrict W) B = 0 := by
    rw [MeasureTheory.Measure.restrict_apply hBmeas]
    have hBW : B ∩ W = B := Set.inter_eq_left.mpr (fun t ht => ht.1)
    rw [hBW, hBvol]
  have hg_eq : ∀ t ∈ W, t ∉ B → g t = deriv F t := by
    intro t htW htB
    have htint : t ∈ interior S := by
      by_contra hnot
      exact htB ⟨htW, hnot⟩
    have hSnhds : S ∈ nhds t := mem_interior_iff_mem_nhds.mp htint
    dsimp [g]
    exact derivWithin_of_mem_nhds hSnhds
  have hae_g_deriv : g =ᵐ[volume.restrict W] deriv F := by
    have hae_notB : ∀ᵐ t ∂(volume.restrict W), t ∉ B := by
      rw [MeasureTheory.ae_iff]
      simpa using hBrestrict
    filter_upwards [MeasureTheory.ae_restrict_mem hWmeas, hae_notB] with t htW htNotB
    exact hg_eq t htW htNotB
  refine ⟨ρ, hρ0, hρδ, ?_⟩
  intro q hq_meas hq_bound hq_supp
  obtain ⟨C, hqC⟩ := hq_bound
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (q 0)) (hqC 0)
  have hq_int : Integrable q ν := by
    refine Integrable.of_bound hq_meas.aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall (fun t => by
      simpa [Real.norm_eq_abs] using hqC t)
  refine ⟨hq_int, ?_, ?_⟩
  · have hW_bound : ∀ t ∈ W, |g t| ≤ M := by
      intro t ht
      simpa [W, S, F, g] using (hW t ht).2.2
    have hvolW : (volume : Measure ℝ) W < ⊤ := by
      have hle : (volume : Measure ℝ) W ≤ volume (Set.Ioo (x - ρ) (x + ρ)) :=
        measure_mono (fun t ht => ht.2)
      refine lt_of_le_of_lt hle ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hq_as : AEStronglyMeasurable q (volume.restrict W) :=
      hq_meas.aestronglyMeasurable
    have hderiv_as : AEStronglyMeasurable (deriv F) (volume.restrict W) :=
      (measurable_deriv F).aestronglyMeasurable
    have hg_as : AEStronglyMeasurable g (volume.restrict W) :=
      hderiv_as.congr hae_g_deriv.symm
    have hprod_as : AEStronglyMeasurable (fun t => q t * g t) (volume.restrict W) :=
      hq_as.mul hg_as
    have hprod_ae_bound :
        ∀ᵐ t ∂(volume.restrict W), ‖q t * g t‖ ≤ C * M := by
      filter_upwards [MeasureTheory.ae_restrict_mem hWmeas] with t htW
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hqC t) (hW_bound t htW) (abs_nonneg _) hC0
    exact IntegrableOn.of_bound hvolW hprod_as (C * M) hprod_ae_bound
  · have hdiff_subset : {t : ℝ | q t ≠ W.indicator q t} ⊆ Sᶜ := by
      intro t ht
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff] at ht ⊢
      intro htS
      by_cases htIoo : t ∈ Set.Ioo (x - ρ) (x + ρ)
      · have htW : t ∈ W := ⟨htS, htIoo⟩
        exact ht (by simp [htW])
      · have hq0 : q t = 0 := by
          by_contra hqne
          exact htIoo (hq_supp hqne)
        have htnotW : t ∉ W := fun hWt => htIoo hWt.2
        have hqeq0 : W.indicator q t = 0 := by
          simp [htnotW]
        exact ht (by rw [hq0, hqeq0])
    have hdiffzero : ν {t : ℝ | q t ≠ W.indicator q t} = 0 := by
      exact measure_mono_null hdiff_subset (MeasureTheory.Measure.measure_compl_support (μ := ν))
    have hq_ae_indicator : q =ᵐ[ν] W.indicator q := by
      change ∀ᵐ t ∂ν, q t = W.indicator q t
      rw [MeasureTheory.ae_iff]
      exact hdiffzero
    have hleft :
        (∫ t : ℝ, q t ∂ν) = ∫ t in W, q t ∂ν := by
      calc
        (∫ t : ℝ, q t ∂ν) = ∫ t : ℝ, W.indicator q t ∂ν :=
          MeasureTheory.integral_congr_ae hq_ae_indicator
        _ = ∫ t in W, q t ∂ν := MeasureTheory.integral_indicator (μ := ν) hWmeas
    let h : ℝ → NNReal := fun t => if t ∈ W then Real.toNNReal (deriv F t) else 0
    have hh_meas : Measurable h := by
      dsimp [h]
      exact Measurable.ite hWmeas
        (measurable_real_toNNReal.comp (measurable_deriv F)) measurable_const
    have hae_notB_vol : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ B := by
      rw [MeasureTheory.ae_iff]
      simpa using hBvol
    have hd_ae :
        (fun t : ℝ => if t ∈ W then ENNReal.ofReal (g t) else 0) =ᵐ[volume]
          (fun t : ℝ => (h t : ENNReal)) := by
      filter_upwards [hae_notB_vol] with t htNotB
      by_cases htW : t ∈ W
      · have heq : g t = deriv F t := hg_eq t htW htNotB
        have hnonneg : 0 ≤ deriv F t := by
          rw [← heq]
          simpa [W, S, F, g] using (hW t htW).2.1
        dsimp [h]
        rw [if_pos htW, if_pos htW, heq, Real.toNNReal_of_nonneg hnonneg]
        exact ENNReal.ofReal_eq_coe_nnreal hnonneg
      · simp [h, htW]
    have hμ' : ν.restrict W = volume.withDensity (fun t : ℝ => (h t : ENNReal)) := by
      rw [hμ]
      simpa [W, S, g] using MeasureTheory.withDensity_congr_ae hd_ae
    have hdensity_int :
        (∫ t in W, q t ∂ν) = ∫ t in W, h t • q t ∂(volume : Measure ℝ) := by
      change (∫ t : ℝ, q t ∂(ν.restrict W)) = _
      calc
        (∫ t : ℝ, q t ∂(ν.restrict W)) =
            ∫ t : ℝ, q t ∂(volume.withDensity (fun t : ℝ => (h t : ENNReal))) := by
              rw [hμ']
        _ = ∫ t : ℝ, h t • q t ∂(volume : Measure ℝ) :=
              integral_withDensity_eq_integral_smul hh_meas q
        _ = ∫ t in W, h t • q t ∂(volume : Measure ℝ) := by
              symm
              refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
              intro t ht
              simp [h, ht]
    have hint_eq :
        (∫ t in W, h t • q t ∂(volume : Measure ℝ)) =
          ∫ t in W, q t * g t ∂(volume : Measure ℝ) := by
      refine MeasureTheory.setIntegral_congr_ae hWmeas ?_
      filter_upwards [hae_notB_vol] with t htNotB htW
      have heq : g t = deriv F t := hg_eq t htW htNotB
      have hnonneg : 0 ≤ deriv F t := by
        rw [← heq]
        simpa [W, S, F, g] using (hW t htW).2.1
      have hhreal : (h t : ℝ) = g t := by
        dsimp [h]
        rw [if_pos htW]
        rw [Real.toNNReal_of_nonneg hnonneg]
        exact heq.symm
      calc
        h t • q t = (h t : ℝ) * q t := by
          rw [NNReal.smul_def, smul_eq_mul]
        _ = (g t) * q t := by rw [hhreal]
        _ = q t * g t := mul_comm _ _
    calc
      (∫ t : ℝ, q t ∂ν) = ∫ t in W, q t ∂ν := hleft
      _ = ∫ t in W, h t • q t ∂(volume : Measure ℝ) := hdensity_int
      _ = ∫ t in W, q t * g t ∂(volume : Measure ℝ) := hint_eq
  /- @proof-region region.target-node.session.b5a2a3561807eb5d end -/

end Statlib.Imported

