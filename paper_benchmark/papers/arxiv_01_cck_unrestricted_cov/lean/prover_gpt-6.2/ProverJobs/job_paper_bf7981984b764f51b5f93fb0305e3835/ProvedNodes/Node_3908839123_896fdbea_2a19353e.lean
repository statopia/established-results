import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem standard_law_gaussian_volume_density_896fdbea : ∀ (d : ℕ) (hd : 1 ≤ d),
    ∃ C : ℝ, 0 < C ∧
      standardLaw d = (volume : Measure (Support d)).withDensity
        (fun x : Support d => ENNReal.ofReal (C * Real.exp (-(‖x‖ ^ (2 : ℕ)) / 2))) := by
  /- @proof-region region.target-node.session.b7ac5c276492e784 begin -/
  intro d hd
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c ^ d, pow_pos hc d, ?_⟩
  let g : ℝ → ENNReal := fun x => ENNReal.ofReal (c * Real.exp (-(x ^ 2) / 2))
  have hg : Measurable g := by fun_prop
  let f : (Fin d → ℝ) → ENNReal := fun x => ∏ i, g (x i)
  have hstd : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by rfl
  have hgauss : gaussianReal 0 1 = (volume : Measure ℝ).withDensity g := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1
    funext x
    simp [gaussianPDF, gaussianPDFReal, g, c]
  have hprod : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
      (volume : Measure (Fin d → ℝ)).withDensity f := by
    rw [hstd]
    apply Measure.pi_eq
    intro s hs
    simp only [hgauss, withDensity_apply _ (MeasurableSet.univ_pi hs),
      withDensity_apply _ (hs _), volume_pi (α := fun _ : Fin d => ℝ)]
    classical
    let G : Fin d → ℝ → ENNReal := fun i => (s i).indicator g
    have hG (i : Fin d) : Measurable (G i) := hg.indicator (hs i)
    have hfactor (n : ℕ) (u : Fin n → ℝ → ENNReal) (hu : ∀ i, Measurable (u i)) :
        (∫⁻ x : Fin n → ℝ, ∏ i, u i (x i) ∂Measure.pi (fun _ => (volume : Measure ℝ))) =
          ∏ i, ∫⁻ t, u i t ∂volume := by
      induction n with
      | zero =>
        simp [lintegral_const, Measure.pi_univ]
      | succ n ih =>
        let a : (Fin n → ℝ) → ENNReal := fun x => ∏ i : Fin n, u i.succ (x i)
        have ha : Measurable a :=
          Finset.measurable_prod _ (fun i _ => (hu i.succ).comp (measurable_pi_apply i))
        let F : ℝ × (Fin n → ℝ) → ENNReal := fun p => u 0 p.1 * a p.2
        have hF : Measurable F := by fun_prop
        have hp := measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
        calc
          _ = ∫⁻ x : Fin (n + 1) → ℝ,
              F (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x)
                ∂Measure.pi (fun _ => (volume : Measure ℝ)) := by
            apply lintegral_congr
            intro x
            rw [Fin.prod_univ_succ]
            rfl
          _ = ∫⁻ p, F p ∂(volume : Measure ℝ).prod
              (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) := hp.lintegral_comp hF
          _ = (∫⁻ t, u 0 t ∂volume) *
              (∫⁻ x, a x ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) :=
            lintegral_prod_mul (hu 0).aemeasurable ha.aemeasurable
          _ = _ := by rw [Fin.prod_univ_succ, show a = _ from rfl, ih _ (fun i => hu i.succ)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    calc
      _ = ∫⁻ x : Fin d → ℝ, ∏ i, G i (x i) ∂Measure.pi (fun _ => (volume : Measure ℝ)) := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hx]
          exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _).symm)
        · rw [Set.indicator_of_notMem hx]
          obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
            simpa only [Set.mem_univ_pi, not_forall] using hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      _ = ∏ i, ∫⁻ t, G i t ∂volume := hfactor d G hG
      _ = _ := Finset.prod_congr rfl (fun i _ => lintegral_indicator (hs i) g)
  have hvolume : Measure.map (EuclideanSpace.equiv (Fin d) ℝ).symm
      (volume : Measure (Fin d → ℝ)) = (volume : Measure (Support d)) :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  have hnorm (x : Support d) : ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  let k : Support d → ENNReal := fun x =>
    ENNReal.ofReal (c ^ d * Real.exp (-(‖x‖ ^ 2) / 2))
  have hk : Measurable k := by fun_prop
  have heq (x : Fin d → ℝ) : f x = k ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
    change (∏ i : Fin d, ENNReal.ofReal (c * Real.exp (-(x i ^ 2) / 2))) = _
    rw [show k ((EuclideanSpace.equiv (Fin d) ℝ).symm x) =
      ENNReal.ofReal (c ^ d * Real.exp (-(∑ i : Fin d, (x i) ^ 2) / 2)) by
        unfold k
        rw [hnorm]
        rfl]
    have hmul (s : Finset (Fin d)) :
        (∏ i ∈ s, ENNReal.ofReal (c * Real.exp (-(x i ^ 2) / 2))) =
          ENNReal.ofReal (∏ i ∈ s, c * Real.exp (-(x i ^ 2) / 2)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi, ih, ENNReal.ofReal_mul
          (mul_nonneg hc.le (Real.exp_pos _).le)]
    rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
    simp only [Finset.card_univ, Fintype.card_fin, ← Finset.sum_div, Finset.sum_neg_distrib]
  unfold standardLaw
  rw [hprod]
  change Measure.map (EuclideanSpace.equiv (Fin d) ℝ).symm
      ((volume : Measure (Fin d → ℝ)).withDensity f) = volume.withDensity k
  have hemb : MeasurableEmbedding (EuclideanSpace.equiv (Fin d) ℝ).symm :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hemb.measurable hs, withDensity_apply f (hemb.measurable hs),
    withDensity_apply k hs, ← hvolume, hemb.restrict_map, hemb.lintegral_map]
  simp only [heq]
  /- @proof-region region.target-node.session.b7ac5c276492e784 end -/

end

end Statlib.Imported

