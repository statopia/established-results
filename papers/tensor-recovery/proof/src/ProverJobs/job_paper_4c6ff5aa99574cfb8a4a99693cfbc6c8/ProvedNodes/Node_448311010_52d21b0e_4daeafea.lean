import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1015406047_98a00a87_d0c4f858
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3063148186_186c99fe_542630a5
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3636515599_95a0667f_3eb74c68
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3785314067_9d95a13a_1c39d27b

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
theorem statopia_math_node_448311010_52d21b0e : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (X : Fin m → Ω → H) (lam : ℝ) (hlam : 0 < lam)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X mu)
    (hint : ∀ i, Integrable (X i) mu)
    (hcenter : ∀ i, ∫ ω, X i ω ∂mu = 0)
    (hexpint : ∀ i, Integrable (fun ω => Real.exp (lam * ‖X i ω‖)) mu)
    (k : Fin m) (s : Finset (Fin m)) (hk : k ∉ s)
    (ih : Integrable (fun ω => Real.cosh (lam * ‖∑ i ∈ s, X i ω‖)) mu ∧
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, X i ω‖) ∂mu ≤
        Real.exp (∑ i ∈ s,
          ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu)),
    Integrable (fun ω => Real.cosh (lam * ‖X k ω + ∑ i ∈ s, X i ω‖)) mu ∧
      ∫ ω, Real.cosh (lam * ‖X k ω + ∑ i ∈ s, X i ω‖) ∂mu ≤
        Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu +
          ∑ i ∈ s,
            ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu) := by
  /- @proof-region region.target-node.session.f3ecbc8cd4bb71d6 begin -/
  intro K _ _ _ _ _ Ω _ mu _ m X lam hlam hmeas hindep hint hcenter hexpint k s hk ih
  obtain ⟨hExpν, hIdν, hCenν, hIntEqν⟩ :=
    statopia_math_node_1015406047_98a00a87 mu (X k) lam hlam (hmeas k) (hint k) (hexpint k) (hcenter k)
  have hBs_meas : Measurable (fun ω => fun i : ↥s => X (i : Fin m) ω) := by
    rw [measurable_pi_iff]
    intro i
    exact hmeas (i : Fin m)
  have hS_aesm : AEStronglyMeasurable (fun ω => ∑ i ∈ s, X i ω) mu := by
    have key : ∀ t : Finset (Fin m), AEStronglyMeasurable (fun ω => ∑ i ∈ t, X i ω) mu := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using aestronglyMeasurable_const (μ := mu) (b := (0 : K))
      | insert a t hat ihs =>
          simp only [Finset.sum_insert hat]
          exact (hint a).aestronglyMeasurable.add ihs
    exact key s
  haveI hνk : IsProbabilityMeasure (Measure.map (X k) mu) :=
    MeasureTheory.Measure.isProbabilityMeasure_map (hmeas k).aemeasurable
  have hindep_blk : X k ⟂ᵢ[mu] (fun ω => fun i : ↥s => X (i : Fin m) ω) := by
    have h0 := ProbabilityTheory.iIndepFun.indepFun_finset ({k} : Finset (Fin m)) s (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_singleton] at hx
      exact hk (hx ▸ hx')) hindep hmeas
    simpa using ProbabilityTheory.IndepFun.comp h0
      (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) measurable_id
  have hsum : ∀ ω : Ω, ∑ i ∈ s, X i ω = ∑ i : ↥s, X (i : Fin m) ω := by
    intro ω
    simpa using (Finset.sum_attach s (fun i => X i ω)).symm
  have hB_aesm : AEStronglyMeasurable (fun ω => ∑ i : ↥s, X (i : Fin m) ω) mu := by
    simpa only [← hsum] using hS_aesm
  have hBint : Integrable (fun ω => Real.cosh (lam * ‖∑ i : ↥s, X (i : Fin m) ω‖)) mu := by
    simpa only [← hsum] using ih.1
  have hYint : Integrable (fun ω => Real.cosh (lam * ‖X k ω‖)) mu := by
    have hg : Measurable (fun x : K => (1 + Real.exp (-(2 * (lam * ‖x‖)))) / 2) := by
      fun_prop
    have hfa : AEStronglyMeasurable (fun ω => (1 + Real.exp (-(2 * (lam * ‖X k ω‖)))) / 2) mu := by
      have h1 : AEStronglyMeasurable (fun x : K => (1 + Real.exp (-(2 * (lam * ‖x‖)))) / 2)
          (Measure.map (X k) mu) := hg.aemeasurable.aestronglyMeasurable
      simpa using h1.comp_aemeasurable (hmeas k).aemeasurable
    have hbound : ∀ᵐ ω ∂mu, ‖(1 + Real.exp (-(2 * (lam * ‖X k ω‖)))) / 2‖ ≤ 1 := by
      refine Eventually.of_forall (fun ω => ?_)
      have ht : (0 : ℝ) ≤ lam * ‖X k ω‖ := mul_nonneg hlam.le (norm_nonneg _)
      have h1 : Real.exp (-(2 * (lam * ‖X k ω‖))) ≤ 1 := by
        have h := Real.exp_le_exp_of_le (show -(2 * (lam * ‖X k ω‖)) ≤ 0 by linarith)
        simpa using h
      have h2 : (0 : ℝ) ≤ Real.exp (-(2 * (lam * ‖X k ω‖))) := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h := (hexpint k).bdd_mul hfa hbound
    have hfun : (fun ω => (1 + Real.exp (-(2 * (lam * ‖X k ω‖)))) / 2 * Real.exp (lam * ‖X k ω‖))
        = fun ω => Real.cosh (lam * ‖X k ω‖) := by
      funext ω
      have h1 : Real.exp (lam * ‖X k ω‖) * Real.exp (-(2 * (lam * ‖X k ω‖)))
          = Real.exp (-(lam * ‖X k ω‖)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.cosh_eq, ← h1]
      ring
    rwa [hfun] at h
  have hcond : ∀ t : ↥s → K,
      ∫ x : K, Real.cosh (lam * ‖x + ∑ i, t i‖) ∂(Measure.map (X k) mu)
        ≤ Real.cosh (lam * ‖∑ i, t i‖) *
            Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu) := by
    intro t
    have hchild := statopia_math_node_3785314067_9d95a13a (ν := Measure.map (X k) mu) hlam hExpν hIdν
      hCenν (∑ i, t i)
    rw [hIntEqν] at hchild
    have hfun : (fun x : K => Real.cosh (lam * ‖x + ∑ i, t i‖))
        = (fun x : K => Real.cosh (lam * ‖(∑ i, t i) + x‖)) := by
      funext x
      rw [add_comm x (∑ i, t i)]
    rw [hfun]
    exact hchild
  have hindep_sum : ProbabilityTheory.IndepFun (fun ω => X k ω)
      (fun ω => ∑ i : ↥s, X (i : Fin m) ω) mu := by
    simpa only [hsum] using
      statopia_math_node_3063148186_186c99fe mu m X hmeas hindep hint k s hk
  obtain ⟨hInt, hBound⟩ :=
    statopia_math_node_3636515599_95a0667f (fun ω => X k ω)
      (fun ω (i : ↥s) => X (i : Fin m) ω) lam
      (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu)
      (hmeas k) hindep_sum (hint k).aestronglyMeasurable hB_aesm hYint hBint hcond
  have hInt' : Integrable (fun ω => Real.cosh (lam * ‖X k ω + ∑ i ∈ s, X i ω‖)) mu := by
    simpa only [hsum] using hInt
  have hBound' : ∫ ω, Real.cosh (lam * ‖X k ω + ∑ i ∈ s, X i ω‖) ∂mu
      ≤ Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu) *
          ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, X i ω‖) ∂mu := by
    simpa only [hsum] using hBound
  refine ⟨hInt', ?_⟩
  calc ∫ ω, Real.cosh (lam * ‖X k ω + ∑ i ∈ s, X i ω‖) ∂mu
      ≤ Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu) *
          ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, X i ω‖) ∂mu := hBound'
    _ ≤ Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu) *
          Real.exp (∑ i ∈ s,
            ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu) :=
        mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
    _ = Real.exp (∫ ω, (Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖) ∂mu
          + ∑ i ∈ s,
              ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu) := by
        rw [Real.exp_add]
  /- @proof-region region.target-node.session.f3ecbc8cd4bb71d6 end -/

end Statlib.Imported
end

