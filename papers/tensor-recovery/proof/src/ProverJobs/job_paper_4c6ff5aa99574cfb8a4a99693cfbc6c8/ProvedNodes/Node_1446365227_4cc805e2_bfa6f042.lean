import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2676307579_33bd8b27_87aae777

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1446365227_4cc805e2 : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (X : Fin m → Ω → H) (B : ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X mu)
    (hint : ∀ i, Integrable (X i) mu)
    (hcenter : ∀ i, ∫ ω, X i ω ∂mu = 0)
    (h2int : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) mu)
    (hBpos : 0 < B)
    (hB : ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂mu ≤ B ^ 2),
    ∀ x : ℝ, 0 < x →
      mu {ω | x ≤ ‖∑ i, X i ω‖}
        ≤ ENNReal.ofReal (B ^ 2) / ENNReal.ofReal (x ^ 2) := by
  /- @proof-region region.target-node.session.6045b3b63c1d0339 begin -/
  intro _ _ _ _ _ _ _ _ mu _ m X B hmeas hindep hint hcenter h2int _ hB x hx
  have hF_int : ∀ i j : Fin m, Integrable (fun ω => inner ℝ (X i ω) (X j ω)) mu := by
    intro i j
    have hdom : Integrable (fun ω => ‖X i ω‖ ^ 2 + ‖X j ω‖ ^ 2) mu := (h2int i).add (h2int j)
    refine hdom.mono' ?_ ?_
    · have hpolar : ∀ ω, inner ℝ (X i ω) (X j ω)
          = (‖X i ω + X j ω‖ ^ 2 - ‖X i ω - X j ω‖ ^ 2) * (4:ℝ)⁻¹ := by
        intro ω
        have h1 := norm_add_sq_real (X i ω) (X j ω)
        have h2 := norm_sub_sq_real (X i ω) (X j ω)
        have h3 : (‖X i ω + X j ω‖ ^ 2 - ‖X i ω - X j ω‖ ^ 2) * (4:ℝ)⁻¹
            = inner ℝ (X i ω) (X j ω) := by
          rw [h1, h2]
          ring
        exact h3.symm
      have hsum : AEStronglyMeasurable (fun ω => X i ω + X j ω) mu :=
        ((hint i).add (hint j)).aestronglyMeasurable
      have hdif : AEStronglyMeasurable (fun ω => X i ω - X j ω) mu :=
        ((hint i).sub (hint j)).aestronglyMeasurable
      have hA : AEStronglyMeasurable (fun ω => ‖X i ω + X j ω‖ ^ 2) mu := hsum.norm.pow 2
      have hB' : AEStronglyMeasurable (fun ω => ‖X i ω - X j ω‖ ^ 2) mu := hdif.norm.pow 2
      have hC : AEStronglyMeasurable
          (fun ω => (‖X i ω + X j ω‖ ^ 2 - ‖X i ω - X j ω‖ ^ 2) * (4:ℝ)⁻¹) mu :=
        (hA.sub hB').mul_const (4:ℝ)⁻¹
      simpa only [hpolar] using hC
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      have h1 : |inner ℝ (X i ω) (X j ω)| ≤ ‖X i ω‖ * ‖X j ω‖ := abs_real_inner_le_norm _ _
      have h2 : ‖X i ω‖ * ‖X j ω‖ ≤ ‖X i ω‖ ^ 2 + ‖X j ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X i ω‖ - ‖X j ω‖)]
      linarith
  have hsq_eq : ∀ ω, ‖∑ i : Fin m, X i ω‖ ^ 2
      = ∑ i : Fin m, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) := by
    intro ω
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact Finset.sum_comm
  have hdouble_int : Integrable (fun ω => ∑ i : Fin m, ∑ j : Fin m,
      inner ℝ (X i ω) (X j ω)) mu :=
    MeasureTheory.integrable_finset_sum Finset.univ
      (fun i _ => MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => hF_int i j))
  have hS_sq_int : Integrable (fun ω => ‖∑ i : Fin m, X i ω‖ ^ 2) mu :=
    hdouble_int.congr (Filter.Eventually.of_forall (fun ω => (hsq_eq ω).symm))
  have hcross : ∀ i j : Fin m, i ≠ j → ∫ ω, inner ℝ (X i ω) (X j ω) ∂mu = 0 := by
    intro i j hij
    exact statopia_math_node_2676307579_33bd8b27 mu (X i) (X j) (hmeas i) (hmeas j)
      (hint i) (hint j) (hcenter i) (hcenter j) (hindep.indepFun hij)
  have hsecond_eq : ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂mu
      = ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂mu := by
    have h1 : ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂mu
        = ∫ ω, ∑ i : Fin m, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu :=
      integral_congr_ae (Filter.Eventually.of_forall hsq_eq)
    have h2 : ∫ ω, ∑ i : Fin m, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu
        = ∑ i : Fin m, ∫ ω, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu :=
      MeasureTheory.integral_finset_sum Finset.univ
        (fun i _ => MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => hF_int i j))
    have h3 : ∀ i : Fin m, ∫ ω, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu
        = ∫ ω, ‖X i ω‖ ^ 2 ∂mu := by
      intro i
      have h3a : ∫ ω, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu
          = ∑ j : Fin m, ∫ ω, inner ℝ (X i ω) (X j ω) ∂mu :=
        MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hF_int i j)
      have h3b : (∑ j : Fin m, ∫ ω, inner ℝ (X i ω) (X j ω) ∂mu)
          = ∫ ω, inner ℝ (X i ω) (X i ω) ∂mu := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          exact hcross i j (fun h => hji h.symm)
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have h3c : ∫ ω, inner ℝ (X i ω) (X i ω) ∂mu = ∫ ω, ‖X i ω‖ ^ 2 ∂mu := by
        simp only [real_inner_self_eq_norm_sq]
      exact h3a.trans (h3b.trans h3c)
    calc ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂mu
        = ∫ ω, ∑ i : Fin m, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu := h1
      _ = ∑ i : Fin m, ∫ ω, ∑ j : Fin m, inner ℝ (X i ω) (X j ω) ∂mu := h2
      _ = ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂mu := Finset.sum_congr rfl (fun i _ => h3 i)
  have hsecond : ∫ ω, ‖∑ i : Fin m, X i ω‖ ^ 2 ∂mu ≤ B ^ 2 := by
    rw [hsecond_eq]
    exact hB
  have hbridge : ∫⁻ ω, ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2) ∂mu
      ≤ ENNReal.ofReal (B ^ 2) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hS_sq_int
      (Filter.Eventually.of_forall (fun ω => by positivity))]
    exact ENNReal.ofReal_le_ofReal hsecond
  have hae : AEMeasurable (fun ω => ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2)) mu :=
    ENNReal.measurable_ofReal.comp_aemeasurable hS_sq_int.aestronglyMeasurable.aemeasurable
  have hε0 : ENNReal.ofReal (x ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.2 (by positivity))
  have hεtop : ENNReal.ofReal (x ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkov : mu {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2)}
      ≤ (∫⁻ ω, ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2) ∂mu) / ENNReal.ofReal (x ^ 2) :=
    MeasureTheory.meas_ge_le_lintegral_div hae hε0 hεtop
  have hsubset : {ω | x ≤ ‖∑ i : Fin m, X i ω‖}
      ⊆ {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2)} := by
    intro ω hω
    have hxω : x ≤ ‖∑ i : Fin m, X i ω‖ := hω
    have h2 : x ^ 2 ≤ ‖∑ i : Fin m, X i ω‖ ^ 2 := by
      have h3 : (0:ℝ) ≤ ‖∑ i : Fin m, X i ω‖ - x := by linarith
      have h4 : (0:ℝ) ≤ ‖∑ i : Fin m, X i ω‖ + x := by
        linarith [norm_nonneg (∑ i : Fin m, X i ω)]
      nlinarith [mul_nonneg h3 h4]
    exact ENNReal.ofReal_le_ofReal h2
  calc mu {ω | x ≤ ‖∑ i : Fin m, X i ω‖}
      ≤ mu {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2)} :=
        measure_mono hsubset
    _ ≤ (∫⁻ ω, ENNReal.ofReal (‖∑ i : Fin m, X i ω‖ ^ 2) ∂mu) / ENNReal.ofReal (x ^ 2) :=
        hmarkov
    _ ≤ ENNReal.ofReal (B ^ 2) / ENNReal.ofReal (x ^ 2) := ENNReal.div_le_div_right hbridge _
  /- @proof-region region.target-node.session.6045b3b63c1d0339 end -/

end Statlib.Imported
end

