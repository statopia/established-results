import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem measure_pi_with_density_fintype_product_28a6ce8e : ∀ (n : ℕ) (μ : Fin n → Measure ℝ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (g : Fin n → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i (x : ℝ), 0 ≤ g i x),
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (g i x)))
      = (Measure.pi μ).withDensity
          (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, g i (x i))) := by
  /- @proof-region region.target-node.session.3585d7d6ec2bfc13 begin -/
  intro n μ hμ g hg_meas hg_nonneg
  haveI hprob : ∀ i, IsProbabilityMeasure (μ i) := hμ
  haveI hsig : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  let ν : Fin n → Measure ℝ :=
    fun i => (μ i).withDensity (fun x => ENNReal.ofReal (g i x))
  haveI hsigν : ∀ i, SigmaFinite (ν i) :=
    fun i => SigmaFinite.withDensity_ofReal (μ := μ i) (g i)
  change Measure.pi ν = _
  refine Measure.pi_eq (μ := ν) ?_
  intro s hs
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hpi_meas]
  let X : (i : Fin n) → ℝ → ENNReal :=
    fun i y => (s i).indicator (fun y => ENNReal.ofReal (g i y)) y
  have hX_meas : ∀ i, Measurable (X i) := by
    intro i
    exact (ENNReal.measurable_ofReal.comp (hg_meas i)).indicator (hs i)
  have hpoint : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i : Fin n, g i (x i))) x
        = ∏ i : Fin n, X i (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · have hxi : ∀ i, x i ∈ s i := Set.mem_univ_pi.mp hx
      simp only [Set.indicator_of_mem hx, X, Set.indicator_of_mem (hxi _)]
      exact ENNReal.ofReal_prod_of_nonneg (fun i _ => hg_nonneg i (x i))
    · have hex : ∃ i, x i ∉ s i := by
        by_contra h
        push_neg at h
        exact hx (Set.mem_univ_pi.mpr h)
      obtain ⟨i, hi⟩ := hex
      have hXi : X i (x i) = 0 := by simp [X, hi]
      rw [Set.indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) hXi]
  have h_int_eq :
      ∫⁻ x in Set.univ.pi s, ENNReal.ofReal (∏ i : Fin n, g i (x i)) ∂Measure.pi μ
        = ∫⁻ x, ∏ i : Fin n, X i (x i) ∂Measure.pi μ := by
    have h_ind :
        ∫⁻ x, (Set.univ.pi s).indicator
            (fun x => ENNReal.ofReal (∏ i : Fin n, g i (x i))) x ∂Measure.pi μ
          = ∫⁻ x in Set.univ.pi s,
              ENNReal.ofReal (∏ i : Fin n, g i (x i)) ∂Measure.pi μ := by
      simpa using (setLIntegral_indicator (μ := Measure.pi μ) hpi_meas
        (fun x => ENNReal.ofReal (∏ i : Fin n, g i (x i))) (t := Set.univ))
    calc
      ∫⁻ x in Set.univ.pi s, ENNReal.ofReal (∏ i : Fin n, g i (x i)) ∂Measure.pi μ
          = ∫⁻ x, (Set.univ.pi s).indicator
              (fun x => ENNReal.ofReal (∏ i : Fin n, g i (x i))) x ∂Measure.pi μ :=
            h_ind.symm
      _ = ∫⁻ x, ∏ i : Fin n, X i (x i) ∂Measure.pi μ := by
            apply lintegral_congr
            intro x
            exact hpoint x
  have h_indep : iIndepFun (fun i x => X i (x i)) (Measure.pi μ) := by
    exact iIndepFun_pi (μ := μ) (X := X) (fun i => (hX_meas i).aemeasurable)
  have hF_meas : ∀ i, Measurable (fun x : Fin n → ℝ => X i (x i)) := by
    intro i
    exact (hX_meas i).comp (measurable_pi_apply i)
  have h_factor :
      ∫⁻ x, ∏ i : Fin n, X i (x i) ∂Measure.pi μ
        = ∏ i : Fin n, ∫⁻ x, X i (x i) ∂Measure.pi μ := by
    simpa using
      (ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
        (Ω := Fin n → ℝ) (μ := Measure.pi μ) (ι := Fin n)
        (s := Finset.univ) (X := fun i x => X i (x i)) h_indep hF_meas)
  have hsing : ∀ i : Fin n,
      ∫⁻ x, X i (x i) ∂Measure.pi μ = ν i (s i) := by
    intro i
    have h1 : ∀ j, μ j Set.univ = 1 := fun j => measure_univ
    have hmarg : Measure.map (Function.eval i) (Measure.pi μ) = μ i := by
      rw [Measure.pi_map_eval]
      simp [h1]
    calc
      ∫⁻ x, X i (x i) ∂Measure.pi μ
          = ∫⁻ y, X i y ∂Measure.map (Function.eval i) (Measure.pi μ) := by
              exact (lintegral_map (hX_meas i) (measurable_pi_apply i)).symm
      _ = ∫⁻ y, X i y ∂μ i := by rw [hmarg]
      _ = ∫⁻ y in s i, ENNReal.ofReal (g i y) ∂μ i := by
              simpa [X] using (setLIntegral_indicator (μ := μ i) (hs i)
                (fun y => ENNReal.ofReal (g i y)) (t := Set.univ))
      _ = ν i (s i) := by
              rw [withDensity_apply _ (hs i)]
  calc
    ∫⁻ x in Set.univ.pi s, ENNReal.ofReal (∏ i : Fin n, g i (x i)) ∂Measure.pi μ
        = ∫⁻ x, ∏ i : Fin n, X i (x i) ∂Measure.pi μ := h_int_eq
    _ = ∏ i : Fin n, ∫⁻ x, X i (x i) ∂Measure.pi μ := h_factor
    _ = ∏ i : Fin n, ν i (s i) := Finset.prod_congr rfl (fun i _ => hsing i)
  /- @proof-region region.target-node.session.3585d7d6ec2bfc13 end -/

end Statlib.Imported

