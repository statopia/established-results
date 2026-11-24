import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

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
theorem statopia_math_node_3636515599_95a0667f : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
    (Y : Ω → H) (g : Ω → ι → H) (lam C : ℝ)
    (hY : Measurable Y)
    (hindep : ProbabilityTheory.IndepFun Y (fun ω => ∑ i, g ω i) mu)
    (hY_ae : AEStronglyMeasurable Y mu)
    (hB_ae : AEStronglyMeasurable (fun ω => ∑ i, g ω i) mu)
    (hY_int : Integrable (fun ω => Real.cosh (lam * ‖Y ω‖)) mu)
    (hB_int : Integrable (fun ω => Real.cosh (lam * ‖∑ i, g ω i‖)) mu)
    (hbound : ∀ t : ι → H,
      ∫ x, Real.cosh (lam * ‖x + ∑ i, t i‖) ∂(Measure.map Y mu)
        ≤ Real.cosh (lam * ‖∑ i, t i‖) * Real.exp C),
    Integrable (fun ω => Real.cosh (lam * ‖Y ω + ∑ i, g ω i‖)) mu ∧
      ∫ ω, Real.cosh (lam * ‖Y ω + ∑ i, g ω i‖) ∂mu
        ≤ Real.exp C * ∫ ω, Real.cosh (lam * ‖∑ i, g ω i‖) ∂mu := by
  /- @proof-region region.target-node.session.b46ca536c3c9f813 begin -/
  classical
  intro H instNAG instIPS instMeas instBorel instComplete ι instFintype Ω instMeasΩ mu instProb Y g
    lam C hY hindep hY_ae hB_ae hY_int hB_int hbound
  have hY_aem : AEMeasurable Y mu := hY.aemeasurable
  have hB_aem : AEMeasurable (fun ω => ∑ i, g ω i) mu := hB_ae.aemeasurable
  have hprobY : IsProbabilityMeasure (Measure.map Y mu) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hY_aem
  have hprobB : IsProbabilityMeasure (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hB_aem
  haveI := hprobY
  haveI := hprobB
  have hcoshH_cont : Continuous (fun y : H => Real.cosh (lam * ‖y‖)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_norm)
  have hexpH_cont : Continuous (fun y : H => Real.exp (|lam| * ‖y‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have hpair_aem : AEMeasurable (fun ω : Ω => (Y ω, ∑ i, g ω i)) mu := hY_aem.prodMk hB_aem
  have hpair_map : Measure.map (fun ω : Ω => (Y ω, ∑ i, g ω i)) mu
      = (Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hY_aem hB_aem).mp hindep
  have hcoshY_aesm : AEStronglyMeasurable (fun x : H => Real.cosh (lam * ‖x‖))
      (Measure.map Y mu) :=
    hcoshH_cont.measurable.aestronglyMeasurable
  have hcoshB_aesm : AEStronglyMeasurable (fun x : H => Real.cosh (lam * ‖x‖))
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    hcoshH_cont.measurable.aestronglyMeasurable
  have hexpY_aesm : AEStronglyMeasurable (fun x : H => Real.exp (|lam| * ‖x‖))
      (Measure.map Y mu) :=
    hexpH_cont.measurable.aestronglyMeasurable
  have hexpB_aesm : AEStronglyMeasurable (fun x : H => Real.exp (|lam| * ‖x‖))
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    hexpH_cont.measurable.aestronglyMeasurable
  have hid_aesm_of : ∀ (ψ : Ω → H), AEStronglyMeasurable ψ mu → AEMeasurable ψ mu →
      AEStronglyMeasurable (fun x : H => x) (Measure.map ψ mu) := by
    intro ψ hψ hψm
    obtain ⟨t, ht_sep, ht_ae⟩ := hψ.isSeparable_ae_range
    have hmeas : MeasurableSet (closure t) := isClosed_closure.measurableSet
    have hsub : ∀ᵐ ω ∂mu, ψ ω ∈ closure t := ht_ae.mono (fun ω h => subset_closure h)
    have hset : {y : H | y = (if y ∈ closure t then y else 0)} = closure t ∪ {0} := by
      ext y
      by_cases hy : y ∈ closure t
      · simp [hy]
      · simp only [hy, if_false, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        tauto
    have hsep : TopologicalSpace.IsSeparable
        (Set.range (fun x : H => if x ∈ closure t then x else 0)) := by
      have hspan : TopologicalSpace.IsSeparable (Submodule.span ℝ t : Set H) :=
        TopologicalSpace.IsSeparable.span (R := ℝ) ht_sep
      have hW : TopologicalSpace.IsSeparable (closure (Submodule.span ℝ t : Set H)) :=
        hspan.closure
      refine hW.mono ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      by_cases hx : x ∈ closure t
      · rw [if_pos hx]
        exact closure_mono (fun y hy => Submodule.subset_span hy) hx
      · rw [if_neg hx]
        exact subset_closure (Submodule.zero_mem (Submodule.span ℝ t))
    have hsm : StronglyMeasurable (fun x : H => if x ∈ closure t then x else 0) := by
      rw [stronglyMeasurable_iff_measurable_separable]
      exact ⟨Measurable.piecewise hmeas measurable_id measurable_const, hsep⟩
    refine ⟨_, hsm, ?_⟩
    change ∀ᵐ (y : H) ∂(Measure.map ψ mu), y = (if y ∈ closure t then y else 0)
    rw [MeasureTheory.ae_map_iff hψm
      (p := fun y => y = (if y ∈ closure t then y else 0))
      (by rw [hset]; exact hmeas.union (measurableSet_singleton 0))]
    filter_upwards [hsub] with ω hω
    simp [hω]
  have hidY_aesm : AEStronglyMeasurable (fun x : H => x) (Measure.map Y mu) :=
    hid_aesm_of Y hY_ae hY_aem
  have hidB_aesm : AEStronglyMeasurable (fun x : H => x)
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    hid_aesm_of (fun ω => ∑ i, g ω i) hB_ae hB_aem
  have hadd_aesm : AEStronglyMeasurable
      (fun z : H × H => z.1 + z.2)
      ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) := by
    have h1 : AEStronglyMeasurable (fun z : H × H => z.1)
        ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) :=
      MeasureTheory.AEStronglyMeasurable.comp_fst hidY_aesm
    have h2 : AEStronglyMeasurable (fun z : H × H => z.2)
        ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) :=
      MeasureTheory.AEStronglyMeasurable.comp_snd hidB_aesm
    have hcont : Continuous (fun p : H × H => p.1 + p.2) := continuous_fst.add continuous_snd
    exact hcont.comp_aestronglyMeasurable (h1.prodMk h2)
  have hcosh_prod_aesm : AEStronglyMeasurable
      (fun z : H × H => Real.cosh (lam * ‖z.1 + z.2‖))
      ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) :=
    hcoshH_cont.comp_aestronglyMeasurable hadd_aesm
  have hpair_aesm : AEStronglyMeasurable
      (fun z : H × H => Real.cosh (lam * ‖z.1 + z.2‖))
      (Measure.map (fun ω : Ω => (Y ω, ∑ i, g ω i)) mu) := by
    simpa only [hpair_map] using hcosh_prod_aesm
  have hνY_int : Integrable (fun x : H => Real.cosh (lam * ‖x‖)) (Measure.map Y mu) :=
    (MeasureTheory.integrable_map_measure hcoshY_aesm hY_aem).mpr (by simpa using hY_int)
  have hνB_int : Integrable (fun x : H => Real.cosh (lam * ‖x‖))
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    (MeasureTheory.integrable_map_measure hcoshB_aesm hB_aem).mpr (by simpa using hB_int)
  have hexp_le_cosh : ∀ y : ℝ, 0 ≤ y →
      Real.exp (|lam| * y) ≤ Real.cosh (lam * y) + Real.cosh (lam * y) := by
    intro y hy
    have habs : |lam| * y = |lam * y| := by rw [abs_mul, abs_of_nonneg hy]
    rw [habs]
    have key : Real.exp |lam * y| ≤ Real.exp (lam * y) + Real.exp (-(lam * y)) := by
      by_cases h : 0 ≤ lam * y
      · rw [abs_of_nonneg h]
        linarith [Real.exp_pos (-(lam * y))]
      · rw [abs_of_neg (not_le.mp h)]
        linarith [Real.exp_pos (lam * y)]
    have hsum : Real.cosh (lam * y) + Real.cosh (lam * y)
        = Real.exp (lam * y) + Real.exp (-(lam * y)) := by
      rw [Real.cosh_eq]
      ring
    rw [hsum]
    exact key
  have hdy : Integrable (fun x : H => Real.cosh (lam * ‖x‖) + Real.cosh (lam * ‖x‖))
      (Measure.map Y mu) := hνY_int.add hνY_int
  have hνY_exp : Integrable (fun x : H => Real.exp (|lam| * ‖x‖)) (Measure.map Y mu) := by
    refine MeasureTheory.Integrable.mono hdy hexpY_aesm ?_
    filter_upwards with x
    have h1 := hexp_le_cosh ‖x‖ (norm_nonneg x)
    have h2 : (0 : ℝ) < Real.exp (|lam| * ‖x‖) := Real.exp_pos _
    have h3 : (0 : ℝ) < Real.cosh (lam * ‖x‖) + Real.cosh (lam * ‖x‖) := by
      linarith [Real.cosh_pos (lam * ‖x‖)]
    simpa only [Real.norm_eq_abs, abs_of_pos h2, abs_of_pos h3] using h1
  have hdB : Integrable (fun x : H => Real.cosh (lam * ‖x‖) + Real.cosh (lam * ‖x‖))
      (Measure.map (fun ω => ∑ i, g ω i) mu) := hνB_int.add hνB_int
  have hνB_exp : Integrable (fun x : H => Real.exp (|lam| * ‖x‖))
      (Measure.map (fun ω => ∑ i, g ω i) mu) := by
    refine MeasureTheory.Integrable.mono hdB hexpB_aesm ?_
    filter_upwards with x
    have h1 := hexp_le_cosh ‖x‖ (norm_nonneg x)
    have h2 : (0 : ℝ) < Real.exp (|lam| * ‖x‖) := Real.exp_pos _
    have h3 : (0 : ℝ) < Real.cosh (lam * ‖x‖) + Real.cosh (lam * ‖x‖) := by
      linarith [Real.cosh_pos (lam * ‖x‖)]
    simpa only [Real.norm_eq_abs, abs_of_pos h2, abs_of_pos h3] using h1
  have hG_int : Integrable
      (fun z : H × H => Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖))
      ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) :=
    MeasureTheory.Integrable.mul_prod hνY_exp hνB_exp
  have hcosh_le_exp : ∀ y : ℝ, Real.cosh y ≤ Real.exp |y| := by
    intro y
    have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp_of_le (le_abs_self y)
    have h2 : Real.exp (-y) ≤ Real.exp |y| :=
      Real.exp_le_exp_of_le (by simpa using le_abs_self (-y))
    have h3 : Real.cosh y = (Real.exp y + Real.exp (-y)) / 2 := Real.cosh_eq y
    rw [h3]
    linarith
  have hpt : ∀ z : H × H,
      ‖Real.cosh (lam * ‖z.1 + z.2‖)‖
        ≤ ‖Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖)‖ := by
    intro z
    have hnorm : ‖z.1 + z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_add_le _ _
    have h1 : |lam * ‖z.1 + z.2‖| ≤ |lam| * (‖z.1‖ + ‖z.2‖) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg lam)
    have h2 : ‖Real.cosh (lam * ‖z.1 + z.2‖)‖ ≤ Real.exp |lam * ‖z.1 + z.2‖| := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact hcosh_le_exp _
    have h3 : Real.exp |lam * ‖z.1 + z.2‖|
        ≤ Real.exp (|lam| * (‖z.1‖ + ‖z.2‖)) := Real.exp_le_exp_of_le h1
    have h4 : Real.exp (|lam| * (‖z.1‖ + ‖z.2‖))
        = Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖) := by
      rw [mul_add, Real.exp_add]
    have h5 : ‖Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖)‖
        = Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖) := by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    rw [h5]
    calc ‖Real.cosh (lam * ‖z.1 + z.2‖)‖
        ≤ Real.exp |lam * ‖z.1 + z.2‖| := h2
      _ ≤ Real.exp (|lam| * (‖z.1‖ + ‖z.2‖)) := h3
      _ = Real.exp (|lam| * ‖z.1‖) * Real.exp (|lam| * ‖z.2‖) := h4
  have hF_int : Integrable (fun z : H × H => Real.cosh (lam * ‖z.1 + z.2‖))
      ((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) :=
    MeasureTheory.Integrable.mono hG_int hcosh_prod_aesm (Filter.Eventually.of_forall hpt)
  have hF_int' : Integrable (fun z : H × H => Real.cosh (lam * ‖z.1 + z.2‖))
      (Measure.map (fun ω : Ω => (Y ω, ∑ i, g ω i)) mu) := by
    simpa only [hpair_map] using hF_int
  have hmap1 : ∫ ω : Ω, Real.cosh (lam * ‖Y ω + ∑ i, g ω i‖) ∂mu
      = ∫ z : H × H, Real.cosh (lam * ‖z.1 + z.2‖)
          ∂((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) := by
    rw [← hpair_map]
    exact (MeasureTheory.integral_map hpair_aem hpair_aesm).symm
  have hmap2 : ∫ z : H × H, Real.cosh (lam * ‖z.1 + z.2‖)
        ∂((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu))
      = ∫ s : H, (∫ x : H, Real.cosh (lam * ‖x + s‖) ∂(Measure.map Y mu))
          ∂(Measure.map (fun ω => ∑ i, g ω i) mu) :=
    MeasureTheory.integral_prod_symm _ hF_int
  have hFfun_int : Integrable
      (fun s : H => ∫ x : H, Real.cosh (lam * ‖x + s‖) ∂(Measure.map Y mu))
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    MeasureTheory.Integrable.integral_prod_right hF_int
  have hFfun_aesm : AEStronglyMeasurable
      (fun s : H => ∫ x : H, Real.cosh (lam * ‖x + s‖) ∂(Measure.map Y mu))
      (Measure.map (fun ω => ∑ i, g ω i) mu) :=
    hFfun_int.aestronglyMeasurable
  have hstep3a : ∫ s : H, (∫ x : H, Real.cosh (lam * ‖x + s‖) ∂(Measure.map Y mu))
        ∂(Measure.map (fun ω => ∑ i, g ω i) mu)
      = ∫ ω : Ω, (∫ x : H, Real.cosh (lam * ‖x + ∑ i, g ω i‖) ∂(Measure.map Y mu)) ∂mu :=
    MeasureTheory.integral_map hB_aem hFfun_aesm
  have hFcomp_int : Integrable
      (fun ω : Ω => ∫ x : H, Real.cosh (lam * ‖x + ∑ i, g ω i‖) ∂(Measure.map Y mu)) mu :=
    (MeasureTheory.integrable_map_measure hFfun_aesm hB_aem).mp hFfun_int
  have hstep3b : ∫ ω : Ω, (∫ x : H, Real.cosh (lam * ‖x + ∑ i, g ω i‖) ∂(Measure.map Y mu)) ∂mu
      ≤ ∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) * Real.exp C ∂mu := by
    refine MeasureTheory.integral_mono_ae hFcomp_int (hB_int.mul_const (Real.exp C)) ?_
    exact Filter.Eventually.of_forall (fun ω => hbound (g ω))
  have hstep4 : ∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) * Real.exp C ∂mu
      = (∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) ∂mu) * Real.exp C :=
    MeasureTheory.integral_mul_const (Real.exp C) _
  refine ⟨?_, ?_⟩
  · exact (MeasureTheory.integrable_map_measure hpair_aesm hpair_aem).mp hF_int'
  · calc ∫ ω : Ω, Real.cosh (lam * ‖Y ω + ∑ i, g ω i‖) ∂mu
        = ∫ z : H × H, Real.cosh (lam * ‖z.1 + z.2‖)
            ∂((Measure.map Y mu).prod (Measure.map (fun ω => ∑ i, g ω i) mu)) := hmap1
      _ = ∫ s : H, (∫ x : H, Real.cosh (lam * ‖x + s‖) ∂(Measure.map Y mu))
            ∂(Measure.map (fun ω => ∑ i, g ω i) mu) := hmap2
      _ = ∫ ω : Ω,
            (∫ x : H, Real.cosh (lam * ‖x + ∑ i, g ω i‖) ∂(Measure.map Y mu)) ∂mu := hstep3a
      _ ≤ ∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) * Real.exp C ∂mu := hstep3b
      _ = (∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) ∂mu) * Real.exp C := hstep4
      _ = Real.exp C * ∫ ω : Ω, Real.cosh (lam * ‖∑ i, g ω i‖) ∂mu := mul_comm _ _
  /- @proof-region region.target-node.session.b46ca536c3c9f813 end -/

end Statlib.Imported
end

