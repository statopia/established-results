import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem conditional_clique_density_rn_deriv_4c48f2f9 : ∀ (m k : ℕ) (μ : ℝ) (π : Equiv.Perm (Fin m)),
    conditionalMeasure m k μ π ≪ nullMeasure m ∧
      ∀ᵐ y ∂(nullMeasure m),
        (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal =
          Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
            (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ)) := by
  /- @proof-region region.target-node.session.525f72b96deaa000 begin -/
  intro m k μ π
  classical
  let S : Set (Edge m) := cliqueEdges m k π
  let ν : Measure ℝ := gaussianReal 0 (1 : NNReal)
  let μe : Edge m → Measure ℝ := fun e =>
    if e ∈ S then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal)
  let d : Edge m → ℝ → ℝ := fun e x =>
    if e ∈ S then Real.exp (μ * x - μ ^ 2 / 2) else 1
  let g : Edge m → ℝ → ENNReal := fun e x => ENNReal.ofReal (d e x)
  let G : (Edge m → ℝ) → ENNReal := fun y => ∏ e : Edge m, g e (y e)
  have hcoord (e : Edge m) : μe e = ν.withDensity (g e) := by
    by_cases he : e ∈ S
    · have h := (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
          (1 : ℝ) (by norm_num) 0 μ).2.1
      simp only [μe, ν, g, d, he, ↓reduceIte]
      have h' : gaussianReal μ (1 : NNReal) =
          (gaussianReal 0 (1 : NNReal)).withDensity
            (fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x - 2⁻¹ * μ * μ))) := by
        simpa only [Real.toNNReal_one, inv_one, one_mul, sub_zero] using h
      rw [h']
      congr 1
      funext x
      congr 2
      ring
    · simp [μe, ν, g, d, he]
  have hdmeas (e : Edge m) : Measurable (d e) := by
    by_cases he : e ∈ S
    · simp only [d, he, ↓reduceIte]
      measurability
    · simp [d, he]
  have hgmeas (e : Edge m) : Measurable (g e) := by
    simp only [g]
    exact ENNReal.measurable_ofReal.comp (hdmeas e)
  have hGmeas : Measurable G := by
    simp only [G]
    exact Finset.measurable_prod Finset.univ
      (fun e _ => (hgmeas e).comp (measurable_pi_apply e))
  have hPi : conditionalMeasure m k μ π = (nullMeasure m).withDensity G := by
    simp only [conditionalMeasure, nullMeasure]
    change Measure.pi μe = (Measure.pi (fun _ : Edge m => ν)).withDensity G
    refine Measure.pi_eq ?_
    intro s hs
    rw [withDensity_apply G (MeasurableSet.univ_pi hs)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs) G]
    have hpoint : ∀ y : Edge m → ℝ,
        (Set.univ.pi s).indicator G y = ∏ e : Edge m, (s e).indicator (g e) (y e) := by
      intro y
      by_cases hy : y ∈ Set.univ.pi s
      · have hy' : ∀ e, y e ∈ s e := (Set.mem_univ_pi).1 hy
        simp only [Set.indicator_of_mem hy, G]
        apply Finset.prod_congr rfl
        intro e _
        simp [hy' e]
      · have hy' : ∃ e, y e ∉ s e := by
          by_contra h
          exact hy ((Set.mem_univ_pi).2 (by simpa using h))
        obtain ⟨e0, he0⟩ := hy'
        rw [Set.indicator_of_notMem hy]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ e0) (by simp [he0])
    have hcongr : ∫⁻ y : Edge m → ℝ,
        (Set.univ.pi s).indicator G y ∂(Measure.pi (fun _ : Edge m => ν)) =
        ∫⁻ y : Edge m → ℝ, ∏ e : Edge m, (s e).indicator (g e) (y e)
          ∂(Measure.pi (fun _ : Edge m => ν)) := by
      apply lintegral_congr
      intro y
      exact hpoint y
    rw [hcongr]
    let hX : Edge m → ℝ → ENNReal := fun e => (s e).indicator (g e)
    have hhXmeas (e : Edge m) : Measurable (hX e) := (hgmeas e).indicator (hs e)
    have hindep : iIndepFun (fun e (y : Edge m → ℝ) => hX e (y e))
        (Measure.pi (fun _ : Edge m => ν)) := by
      refine iIndepFun_pi ?_
      intro e
      exact (hhXmeas e).aemeasurable
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.univ)
      (fun e (y : Edge m → ℝ) => hX e (y e)) hindep
      (fun e => (hhXmeas e).comp (measurable_pi_apply e))]
    refine Finset.prod_congr rfl ?_
    intro e _
    have hmarg : ∫⁻ y : Edge m → ℝ, hX e (y e)
        ∂(Measure.pi (fun _ : Edge m => ν)) = ∫⁻ x : ℝ, hX e x ∂ν := by
      have hmp := measurePreserving_eval (fun _ : Edge m => ν) e
      conv_rhs => rw [← hmp.map_eq]
      rw [lintegral_map (hhXmeas e) (measurable_pi_apply e)]
    have hint : ∫⁻ x : ℝ, hX e x ∂ν = ν.withDensity (g e) (s e) := by
      simp only [hX]
      rw [lintegral_indicator (hs e) (g e)]
      rw [withDensity_apply (g e) (hs e)]
    rw [hmarg, hint, hcoord e]
  let T : Finset (Edge m) := Finset.univ.filter (fun e => e ∈ S)
  have hTS : (↑T : Set (Edge m)) = S := by
    ext e
    simp [T]
  have hcardT : T.card = S.ncard := by
    rw [← Set.ncard_coe_finset T, hTS]
  have hd_nonneg (e : Edge m) (x : ℝ) : 0 ≤ d e x := by
    by_cases he : e ∈ S
    · simp only [d, he, ↓reduceIte]
      positivity
    · simp [d, he]
  have hG_eq (y : Edge m → ℝ) :
      G y = ENNReal.ofReal (Real.exp (μ * (∑ e : Edge m, S.indicator y e) -
        (μ ^ 2 / 2) * (S.ncard : ℝ))) := by
    have hprod_d : (∏ e : Edge m, d e (y e)) =
        ∏ e ∈ T, Real.exp (μ * y e - μ ^ 2 / 2) := by
      calc
        (∏ e : Edge m, d e (y e)) =
            ∏ e : Edge m, (if e ∈ S then Real.exp (μ * y e - μ ^ 2 / 2)
              else (1 : ℝ)) := by
              apply Finset.prod_congr rfl
              intro e _
              simp only [d]
        _ = ∏ e : Edge m, (if e ∈ T then Real.exp (μ * y e - μ ^ 2 / 2)
              else (1 : ℝ)) := by
              apply Finset.prod_congr rfl
              intro e _
              by_cases he : e ∈ S
              · have heT : e ∈ T := by simp [T, he]
                simp [he, heT]
              · have heT : e ∉ T := by simp [T, he]
                simp [he, heT]
        _ = ∏ e ∈ T, Real.exp (μ * y e - μ ^ 2 / 2) := by
              rw [Finset.prod_ite_mem_eq]
    have hsum_indicator : (∑ e : Edge m, S.indicator y e) = ∑ e ∈ T, y e := by
      simp only [Set.indicator]
      rw [← Finset.sum_filter]
    have hsum_exp :
        (∑ e ∈ T, (μ * y e - μ ^ 2 / 2)) =
          μ * (∑ e : Edge m, S.indicator y e) - (μ ^ 2 / 2) * (S.ncard : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hsum_indicator]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : (T.card : ℝ) = (S.ncard : ℝ) := by exact_mod_cast hcardT
      rw [hcardR]
      ring
    calc
      G y = ∏ e : Edge m, ENNReal.ofReal (d e (y e)) := rfl
      _ = ENNReal.ofReal (∏ e : Edge m, d e (y e)) := by
            rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
              (f := fun e => d e (y e)) (fun e _ => hd_nonneg e (y e))]
      _ = ENNReal.ofReal (∏ e ∈ T, Real.exp (μ * y e - μ ^ 2 / 2)) := by
            rw [hprod_d]
      _ = ENNReal.ofReal (Real.exp (∑ e ∈ T, (μ * y e - μ ^ 2 / 2))) := by
            rw [Real.exp_sum]
      _ = ENNReal.ofReal (Real.exp (μ * (∑ e : Edge m, S.indicator y e) -
            (μ ^ 2 / 2) * (S.ncard : ℝ))) := by
            rw [hsum_exp]
  constructor
  · rw [hPi]
    exact withDensity_absolutelyContinuous (nullMeasure m) G
  · have hrn : Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m)
        =ᶠ[ae (nullMeasure m)] G := by
      rw [hPi]
      haveI : SigmaFinite (nullMeasure m) := by
        change SigmaFinite (Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal)))
        infer_instance
      exact Measure.rnDeriv_withDensity (nullMeasure m) hGmeas
    filter_upwards [hrn] with y hy
    rw [hy, hG_eq y]
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  /- @proof-region region.target-node.session.525f72b96deaa000 end -/

end Statlib.Imported

