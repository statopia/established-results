import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem standard_law_eq_gaussian_density_13ba7fe8 : ∀ (r : ℕ),
    ∃ c : ℝ, 0 < c ∧
      standardLaw r = (volume : Measure (Support r)).withDensity
        (fun x : Support r => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ (2 : ℕ)) / 2))) := by
  /- @proof-region region.target-node.session.ec447015917751c8 begin -/
  intro r
  let a : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have ha : 0 < a := by
    dsimp [a]
    positivity
  refine ⟨a ^ r, pow_pos ha _, ?_⟩
  let ν : Measure (Fin r → ℝ) := Measure.pi (fun _ : Fin r => (volume : Measure ℝ))
  let g : ℝ → ENNReal := gaussianPDF 0 1
  have hg : Measurable g := measurable_gaussianPDF 0 1
  have hgLaw : gaussianReal 0 1 = (volume : Measure ℝ).withDensity g :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hprod : _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r =
      ν.withDensity (fun y => ∏ i, g (y i)) := by
    change Measure.pi (fun _ : Fin r => gaussianReal 0 1) = _
    apply Measure.pi_eq
    intro s hs
    simp only [hgLaw]
    have hrect : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)
    have hrectInt : (∫⁻ y in Set.univ.pi s, ∏ i, g (y i) ∂ν) =
        ∏ i, ∫⁻ t in s i, g t ∂(volume : Measure ℝ) := by
      classical
      have hFubini (n : ℕ) (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
          (∫⁻ y, ∏ i, f i (y i) ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) =
          ∏ i, ∫⁻ t, f i t ∂(volume : Measure ℝ) := by
        induction n with
        | zero =>
          rw [Measure.pi_of_empty, lintegral_dirac]
          simp
        | succ n ih =>
          let p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
          let F : ℝ × (Fin n → ℝ) → ENNReal :=
            fun z => f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i)
          have hp : MeasurePreserving p
              (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))
              ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) :=
            measurePreserving_piFinSuccAbove _ 0
          have hsplit (y : Fin (n + 1) → ℝ) : (∏ i, f i (y i)) = F (p y) := by
            rw [Fin.prod_univ_succ]
            rfl
          simp only [hsplit]
          rw [hp.lintegral_comp_emb p.measurableEmbedding F]
          dsimp only [F]
          have htail : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)) :=
            Finset.measurable_prod Finset.univ (fun (i : Fin n) _ =>
              (hf i.succ).comp (measurable_pi_apply i))
          rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
            ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]
      let f : Fin r → ℝ → ENNReal := fun i => (s i).indicator g
      have hind (y : Fin r → ℝ) :
          (Set.univ.pi s).indicator (fun y => ∏ i, g (y i)) y = ∏ i, f i (y i) := by
        by_cases hy : y ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hy]
          apply Finset.prod_congr rfl
          intro i _
          exact (Set.indicator_of_mem (Set.mem_univ_pi.mp hy i) g).symm
        · rw [Set.indicator_of_notMem hy]
          rw [Set.mem_univ_pi, not_forall] at hy
          obtain ⟨i, hi⟩ := hy
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi g)).symm
      calc
        _ = ∫⁻ y, (Set.univ.pi s).indicator (fun y => ∏ i, g (y i)) y ∂ν :=
          (lintegral_indicator hrect _).symm
        _ = ∫⁻ y, ∏ i, f i (y i) ∂ν := lintegral_congr hind
        _ = ∏ i, ∫⁻ t, f i t ∂(volume : Measure ℝ) :=
          hFubini r f (fun i => hg.indicator (hs i))
        _ = _ := Finset.prod_congr rfl (fun i _ => lintegral_indicator (hs i) g)
    rw [withDensity_apply _ hrect, hrectInt]
    congr 1
    funext i
    rw [withDensity_apply _ (hs i)]
  let e := (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm
  have he : MeasurePreserving e.symm ν (volume : Measure (Support r)) := by
    simpa only [ν, volume_pi] using PiLp.volume_preserving_toLp (Fin r)
  have hform (x : Support r) : (∏ i, g (e x i)) =
      ENNReal.ofReal (a ^ r * Real.exp (-(‖x‖ ^ (2 : ℕ)) / 2)) := by
    have hsingle (t : ℝ) : g t = ENNReal.ofReal (a * Real.exp (-(t ^ 2) / 2)) := by
      simp [g, a, gaussianPDF_def, gaussianPDFReal_def]
    have hcast (s : Finset (Fin r)) :
        (∏ i ∈ s, ENNReal.ofReal (a * Real.exp (-((e x i) ^ 2) / 2))) =
          ENNReal.ofReal (∏ i ∈ s, a * Real.exp (-((e x i) ^ 2) / 2)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi, ih]
        exact (ENNReal.ofReal_mul (p := a * Real.exp (-((e x i) ^ 2) / 2)) (by positivity)).symm
    calc
      (∏ i, g (e x i)) = ENNReal.ofReal (∏ i, a * Real.exp (-((e x i) ^ 2) / 2)) := by
        simp only [hsingle]
        exact hcast _
      _ = _ := by
        congr 1
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 2
        rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        change (x.ofLp i) ^ 2 = ‖x.ofLp i‖ ^ 2
        rw [Real.norm_eq_abs, sq_abs]
  rw [standardLaw, hprod]
  change Measure.map e.symm (ν.withDensity (fun y => ∏ i, g (y i))) = _
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs,
    withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
  rw [← (he.restrict_preimage hs).lintegral_comp_emb e.symm.measurableEmbedding]
  apply lintegral_congr
  intro y
  simpa only [e.apply_symm_apply] using hform (e.symm y)
  /- @proof-region region.target-node.session.ec447015917751c8 end -/

end

end Statlib.Imported

