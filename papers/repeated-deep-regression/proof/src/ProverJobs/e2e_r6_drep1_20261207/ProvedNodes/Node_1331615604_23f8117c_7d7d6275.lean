import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1331615604_23f8117c : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (A b : ℝ)
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hdev : ∀ T : ℝ, 0 ≤ T → μ.real {ω : Ω | A + b * T < Z ω} ≤ Real.exp (-T)),
    ∫ ω, Z ω ∂μ ≤ A + b := by
  /- @proof-region region.target-node.session.828e317f19d5a7f3 begin -/
  intro Ω inst μ hμ Z A b _hZ_meas hZ_int hZ_nonneg hA hb h_dev
  have hlc : ∫ ω, Z ω ∂μ = ∫ t in Set.Ioi (0 : ℝ), μ.real {ω | t < Z ω} :=
    hZ_int.integral_eq_integral_meas_lt hZ_nonneg
  rw [hlc]
  rcases lt_or_eq_of_le hb with hbpos | hb0
  · have hbne : b ≠ 0 := ne_of_gt hbpos
    have hf_anti : Antitone (fun t : ℝ => μ.real {ω | t < Z ω}) := by
      intro t₁ t₂ ht
      exact measureReal_mono (fun ω hω => lt_of_le_of_lt ht hω)
    have hf_meas : Measurable (fun t : ℝ => μ.real {ω | t < Z ω}) := hf_anti.measurable
    have hreal_univ : μ.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
    have hle_one : ∀ t : ℝ, μ.real {ω | t < Z ω} ≤ 1 := by
      intro t
      have h := measureReal_mono (μ := μ) (Set.subset_univ {ω | t < Z ω})
      rwa [hreal_univ] at h
    have hvol_Ioc : volume (Set.Ioc (0:ℝ) A) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hInt_f_Ioc : IntegrableOn (fun t : ℝ => μ.real {ω | t < Z ω}) (Set.Ioc 0 A) := by
      refine MeasureTheory.IntegrableOn.of_bound hvol_Ioc ?_ 1 ?_
      · exact hf_meas.aestronglyMeasurable.restrict
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
        exact hle_one t
    have hInt_one_Ioc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 A) := by
      refine MeasureTheory.integrableOn_const (μ := volume) (s := Set.Ioc 0 A) (C := (1:ℝ)) ?_ ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · simp
    have hIoc_le : ∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω} ≤ A := by
      have hmono : ∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω} ≤ ∫ t in Set.Ioc 0 A, (1:ℝ) :=
        MeasureTheory.integral_mono_ae hInt_f_Ioc hInt_one_Ioc
          (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
              exact hle_one t)
      have hval : ∫ t in Set.Ioc 0 A, (1:ℝ) = A := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hA]
        simp
      rwa [hval] at hmono
    have ha : (-(1/b) : ℝ) < 0 := by
      have h1 : (0:ℝ) < 1/b := by positivity
      linarith
    have hInt_maj : IntegrableOn (fun t : ℝ => Real.exp (A/b) * Real.exp ((-(1/b)) * t)) (Set.Ioi A) := by
      simpa using (integrableOn_exp_mul_Ioi (a := -(1/b)) ha A).const_mul (Real.exp (A/b))
    have hf_le_maj : ∀ᵐ t ∂(volume.restrict (Set.Ioi A)),
        (fun t : ℝ => μ.real {ω | t < Z ω}) t ≤ Real.exp (A/b) * Real.exp ((-(1/b)) * t) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have htA : A < t := Set.mem_Ioi.mp ht
      have hTn : 0 ≤ (t - A)/b := div_nonneg (by linarith) (le_of_lt hbpos)
      have hdevt := h_dev ((t - A)/b) hTn
      have heq : A + b * ((t - A)/b) = t := by field_simp; ring
      rw [heq] at hdevt
      have hexp : Real.exp (-((t - A)/b)) = Real.exp (A/b) * Real.exp ((-(1/b)) * t) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      rwa [hexp] at hdevt
    have hInt_f_IoiA : IntegrableOn (fun t : ℝ => μ.real {ω | t < Z ω}) (Set.Ioi A) := by
      refine Integrable.mono hInt_maj hf_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [hf_le_maj] with t ht
      have ha1 : ‖(fun t : ℝ => μ.real {ω | t < Z ω}) t‖ = μ.real {ω | t < Z ω} := by
        rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
      have ha2 : ‖Real.exp (A/b) * Real.exp ((-(1/b)) * t)‖
          = Real.exp (A/b) * Real.exp ((-(1/b)) * t) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ‖(fun t : ℝ => μ.real {ω | t < Z ω}) t‖
          = μ.real {ω | t < Z ω} := ha1
        _ ≤ Real.exp (A/b) * Real.exp ((-(1/b)) * t) := ht
        _ = ‖Real.exp (A/b) * Real.exp ((-(1/b)) * t)‖ := ha2.symm
    have hIoiA_le : ∫ t in Set.Ioi A, μ.real {ω | t < Z ω} ≤ b := by
      have hval : ∫ t in Set.Ioi A, Real.exp (A/b) * Real.exp ((-(1/b)) * t) = b := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -(1/b)) ha A]
        have hcA : (-(1/b) : ℝ) * A = -(A/b) := by ring
        rw [hcA]
        have hdiv : -Real.exp (-(A/b)) / (-(1/b) : ℝ) = b * Real.exp (-(A/b)) := by
          field_simp
        rw [hdiv]
        have hexp : Real.exp (A/b) * Real.exp (-(A/b)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [← mul_assoc, mul_comm (Real.exp (A/b)) b, mul_assoc, hexp, mul_one]
      have hmono : ∫ t in Set.Ioi A, μ.real {ω | t < Z ω} ≤
          ∫ t in Set.Ioi A, Real.exp (A/b) * Real.exp ((-(1/b)) * t) :=
        MeasureTheory.integral_mono_ae hInt_f_IoiA hInt_maj hf_le_maj
      rwa [hval] at hmono
    have hsplit : ∫ t in Set.Ioi (0:ℝ), μ.real {ω | t < Z ω}
        = (∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω}) + (∫ t in Set.Ioi A, μ.real {ω | t < Z ω}) := by
      have hdisj : Disjoint (Set.Ioc 0 A) (Set.Ioi A) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hx'
        exact (not_lt.mpr hx.2) hx'
      have hunion : Set.Ioc (0:ℝ) A ∪ Set.Ioi A = Set.Ioi 0 := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact h1
          · exact lt_of_le_of_lt hA h3
        · intro h
          by_cases hxA : x ≤ A
          · exact Or.inl ⟨h, hxA⟩
          · exact Or.inr (lt_of_not_ge hxA)
      have h1 : ∫ t in Set.Ioi (0:ℝ), μ.real {ω | t < Z ω}
          = ∫ t in Set.Ioc 0 A ∪ Set.Ioi A, μ.real {ω | t < Z ω} := by rw [hunion]
      rw [h1]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hInt_f_Ioc hInt_f_IoiA
    rw [hsplit]
    exact add_le_add hIoc_le hIoiA_le
  · subst hb0
    have hf_anti : Antitone (fun t : ℝ => μ.real {ω | t < Z ω}) := by
      intro t₁ t₂ ht
      exact measureReal_mono (fun ω hω => lt_of_le_of_lt ht hω)
    have hf_meas : Measurable (fun t : ℝ => μ.real {ω | t < Z ω}) := hf_anti.measurable
    have hreal_univ : μ.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
    have hle_one : ∀ t : ℝ, μ.real {ω | t < Z ω} ≤ 1 := by
      intro t
      have h := measureReal_mono (μ := μ) (Set.subset_univ {ω | t < Z ω})
      rwa [hreal_univ] at h
    have hdev0 : ∀ T : ℝ, 0 ≤ T → μ.real {ω | A < Z ω} ≤ Real.exp (-T) := by
      intro T hT
      have h := h_dev T hT
      simpa using h
    have hAZ_zero : μ.real {ω | A < Z ω} = 0 := by
      apply le_antisymm _ (measureReal_nonneg)
      apply le_of_forall_pos_le_add
      intro ε hε
      have hstep : μ.real {ω | A < Z ω} ≤ Real.exp (-(max 0 (-Real.log ε))) :=
        hdev0 (max 0 (-Real.log ε)) (le_max_left _ _)
      have hexp_le : Real.exp (-(max 0 (-Real.log ε))) ≤ ε := by
        have hlog : -(max 0 (-Real.log ε)) ≤ Real.log ε := by
          have h2 : -Real.log ε ≤ max 0 (-Real.log ε) := le_max_right _ _
          linarith
        calc Real.exp (-(max 0 (-Real.log ε))) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hlog
          _ = ε := Real.exp_log hε
      linarith
    have hf_zero : ∀ t : ℝ, A < t → μ.real {ω | t < Z ω} = 0 := by
      intro t ht
      have hle : μ.real {ω | t < Z ω} ≤ μ.real {ω | A < Z ω} :=
        measureReal_mono (fun ω hω => lt_trans ht hω)
      rw [hAZ_zero] at hle
      exact le_antisymm hle (measureReal_nonneg)
    have hzf : (fun t : ℝ => μ.real {ω | t < Z ω}) =ᵐ[volume.restrict (Set.Ioi A)] (fun _ => (0:ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hf_zero t (Set.mem_Ioi.mp ht)
    have hInt_f_IoiA : IntegrableOn (fun t : ℝ => μ.real {ω | t < Z ω}) (Set.Ioi A) := by
      have hz : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Set.Ioi A) := MeasureTheory.integrableOn_zero
      refine Integrable.mono hz hf_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have htA : A < t := Set.mem_Ioi.mp ht
      simp [hf_zero t htA]
    have hvol_Ioc : volume (Set.Ioc (0:ℝ) A) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hInt_f_Ioc : IntegrableOn (fun t : ℝ => μ.real {ω | t < Z ω}) (Set.Ioc 0 A) := by
      refine MeasureTheory.IntegrableOn.of_bound hvol_Ioc ?_ 1 ?_
      · exact hf_meas.aestronglyMeasurable.restrict
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
        exact hle_one t
    have hInt_one_Ioc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 A) := by
      refine MeasureTheory.integrableOn_const (μ := volume) (s := Set.Ioc 0 A) (C := (1:ℝ)) ?_ ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · simp
    have hIoc_le : ∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω} ≤ A := by
      have hmono : ∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω} ≤ ∫ t in Set.Ioc 0 A, (1:ℝ) :=
        MeasureTheory.integral_mono_ae hInt_f_Ioc hInt_one_Ioc
          (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
              exact hle_one t)
      have hval : ∫ t in Set.Ioc 0 A, (1:ℝ) = A := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hA]
        simp
      rwa [hval] at hmono
    have hIoiA_zero : ∫ t in Set.Ioi A, μ.real {ω | t < Z ω} = 0 := by
      rw [MeasureTheory.integral_congr_ae hzf, MeasureTheory.integral_zero]
    have hsplit : ∫ t in Set.Ioi (0:ℝ), μ.real {ω | t < Z ω}
        = (∫ t in Set.Ioc 0 A, μ.real {ω | t < Z ω}) + (∫ t in Set.Ioi A, μ.real {ω | t < Z ω}) := by
      have hdisj : Disjoint (Set.Ioc 0 A) (Set.Ioi A) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hx'
        exact (not_lt.mpr hx.2) hx'
      have hunion : Set.Ioc (0:ℝ) A ∪ Set.Ioi A = Set.Ioi 0 := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact h1
          · exact lt_of_le_of_lt hA h3
        · intro h
          by_cases hxA : x ≤ A
          · exact Or.inl ⟨h, hxA⟩
          · exact Or.inr (lt_of_not_ge hxA)
      have h1 : ∫ t in Set.Ioi (0:ℝ), μ.real {ω | t < Z ω}
          = ∫ t in Set.Ioc 0 A ∪ Set.Ioi A, μ.real {ω | t < Z ω} := by rw [hunion]
      rw [h1]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hInt_f_Ioc hInt_f_IoiA
    rw [hsplit]
    linarith [hIoc_le, hIoiA_zero]
  /- @proof-region region.target-node.session.828e317f19d5a7f3 end -/

end

end Statlib.Imported

