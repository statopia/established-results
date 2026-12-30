import Lean
import ProverJobs.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Vocabulary
import ProverJobs.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.ProvedNodes
import ProverJobs.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Base

namespace PaperProofTasks.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb

open MeasureTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_7cfdf1f611e34dd5ac39c225b10f48bb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (K : E → ProbabilityMeasure Z)
    (hprofile : ∀ (x x' : E) (A : Set Z), MeasurableSet A →
      (K x : Measure Z) A ≤
        ENNReal.ofReal (Real.exp (kappa * ‖x - x'‖)) * (K x' : Measure Z) A +
          ENNReal.ofReal (TVModulus.delta kappa ‖x - x'‖)) :
    ∀ x x' : E,
      TVModulus.distance (K x) (K x') ≤ TVModulus.omega kappa ‖x - x'‖
:= by
  /- @proof-region region.root.c1e5bd5fdc11 begin -/
  have hnonneg : ∀ (P : ProbabilityMeasure Z) (A : Set Z), 0 ≤ (P : Measure Z).real A := by
    intro P A
    exact ENNReal.toReal_nonneg
  have hleone : ∀ (P : ProbabilityMeasure Z) (A : Set Z), (P : Measure Z).real A ≤ 1 := by
    intro P A
    have h := ENNReal.toReal_mono (b := 1) (by simp) (prob_le_one (μ := (P : Measure Z)) (s := A))
    simpa only [measureReal_def, ENNReal.toReal_one] using h
  have hsigned : ∀ (u v : E) (A : Set Z), MeasurableSet A →
      (K u : Measure Z).real A - (K v : Measure Z).real A ≤ TVModulus.phi kappa ‖u - v‖ := by
    intro u v A hA
    let d : ℝ := ‖u - v‖
    let c : ℝ := Real.exp (kappa * d)
    let t : ℝ := TVModulus.delta kappa d
    have hd : 0 ≤ d := by positivity
    have hc : 1 ≤ c := Real.one_le_exp (mul_nonneg hkappa.1 hd)
    have hphi : 0 ≤ TVModulus.phi kappa d := by
      unfold TVModulus.phi
      split_ifs
      · exact hd
      · exact div_nonneg (by change 0 ≤ c - 1; linarith) hkappa.1
    have hid : kappa * TVModulus.phi kappa d = c - 1 := by
      by_cases hk : kappa = 0
      · simp [TVModulus.phi, c, hk]
      · rw [TVModulus.phi, if_neg hk, mul_comm]
        exact div_mul_cancel₀ _ hk
    have ht : 0 ≤ t := mul_nonneg (by linarith [hkappa.2]) hphi
    have hsum : c - 1 + t = TVModulus.phi kappa d := by
      change c - 1 + (1 - kappa) * TVModulus.phi kappa d = TVModulus.phi kappa d
      rw [← hid]
      ring
    have hm : (K v : Measure Z) A ≠ ⊤ := measure_ne_top _ _
    have hmul : ENNReal.ofReal c * (K v : Measure Z) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
    have hp : (K u : Measure Z) A ≤ ENNReal.ofReal c * (K v : Measure Z) A + ENNReal.ofReal t :=
      hprofile u v A hA
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmul, ENNReal.ofReal_ne_top⟩) hp
    rw [ENNReal.toReal_add hmul ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ c by linarith), ENNReal.toReal_ofReal ht] at hr
    change (K u : Measure Z).real A ≤ c * (K v : Measure Z).real A + t at hr
    change (K u : Measure Z).real A - (K v : Measure Z).real A ≤ TVModulus.phi kappa d
    calc
      _ ≤ (c - 1) * (K v : Measure Z).real A + t := by linarith
      _ ≤ (c - 1) * 1 + t := by
        have hq := hleone (K v) A
        gcongr <;> linarith
      _ = TVModulus.phi kappa d := by rw [mul_one, hsum]
  intro x x'
  unfold TVModulus.distance TVModulus.omega
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro r ⟨A, hA, rfl⟩
    have hforward := hsigned x x' A hA
    have hreverse := hsigned x' x A hA
    rw [norm_sub_rev x' x] at hreverse
    apply le_min
    · exact abs_le.mpr ⟨by linarith [hnonneg (K x) A, hleone (K x') A],
        by linarith [hleone (K x) A, hnonneg (K x') A]⟩
    · exact abs_le.mpr ⟨by linarith, hforward⟩
  /- @proof-region region.root.c1e5bd5fdc11 end -/

end Statlib.Imported

