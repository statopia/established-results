import Statlib.HypothesisTesting.Nonparametric.MannWhitney
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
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
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3931315607_b0270587 : ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
    {Ωp : Type*} [MeasurableSpace Ωp]
    {Ωy : Type*} [MeasurableSpace Ωy]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (φ : Ωp → ι → ℝ)
    (hφ_meas : ∀ i, Measurable (fun ω => φ ω i))
    (hφ_ind : iIndepFun (fun i (ω : Ωp) => φ ω i) μ)
    (hφ_rad : ∀ i ω, φ ω i = 1 ∨ φ ω i = -1)
    (hφ_law : ∀ i, μ.real {ω | φ ω i = 1} = (1 / 2 : ℝ))
    (Y : Ωp → Ωy)
    (hY : Measurable Y)
    (h_indep :
      Indep (MeasurableSpace.comap (fun ω => fun i => φ ω i)
          (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap Y (inferInstance : MeasurableSpace Ωy)) μ)
    (Ψ : (ι → ℝ) → Ωy → ℝ)
    (hΨ : Measurable (Function.uncurry Ψ))
    (h_int_free : Integrable (fun ω => Ψ (fun i => φ ω i) (Y ω)) μ)
    (h_int_pattern : ∀ s : ι → Bool,
      Integrable (fun ω => Ψ (fun i => repeatedMeasuresRademacherSign (s i)) (Y ω)) μ),
    ∫ ω, Ψ (fun i => φ ω i) (Y ω) ∂μ
      = (Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ s : ι → Bool,
            ∫ ω, Ψ (fun i => repeatedMeasuresRademacherSign (s i)) (Y ω) ∂μ := by
  /- @proof-region region.target-node.session.19c924ab98269dd3 begin -/
  classical
  intro ι hFintype hDecEq Ωp hΩp Ωy hΩy μ hμprob φ hφ_meas hφ_ind hφ_rad hφ_law Y hY h_indep Ψ hΨ h_int_free h_int_pattern
  set ν : Measure Ωy := Measure.map Y μ with hν
  haveI : IsProbabilityMeasure ν := by
    rw [hν]
    exact Measure.isProbabilityMeasure_map hY.aemeasurable
  haveI : ∀ i : ι, IsProbabilityMeasure (Measure.map (fun ω : Ωp => φ ω i) μ) := fun i =>
    Measure.isProbabilityMeasure_map (hφ_meas i).aemeasurable
  set a : ℝ≥0∞ := (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ with ha
  set v : (ι → Bool) → (ι → ℝ) := fun s => repeatedMeasuresRademacherSign ∘ s with hv
  set C : Measure (ι → ℝ) := a • Measure.sum (fun s : ι → Bool => Measure.dirac (v s)) with hC
  have htrue : ∀ i : ι, μ {ω : Ωp | φ ω i = 1} = (1 / 2 : ℝ≥0∞) := by
    intro i
    have hne : μ {ω : Ωp | φ ω i = 1} ≠ ⊤ := measure_ne_top μ _
    have hlaw : (μ {ω : Ωp | φ ω i = 1}).toReal = (1 / 2 : ℝ) := hφ_law i
    calc μ {ω : Ωp | φ ω i = 1}
        = ENNReal.ofReal ((μ {ω : Ωp | φ ω i = 1}).toReal) := (ENNReal.ofReal_toReal hne).symm
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [hlaw]
      _ = (1 / 2 : ℝ≥0∞) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
  have hfalse : ∀ i : ι, μ {ω : Ωp | φ ω i = -1} = (1 / 2 : ℝ≥0∞) := by
    intro i
    have hmeas1 : MeasurableSet {ω : Ωp | φ ω i = 1} := (hφ_meas i) (measurableSet_singleton 1)
    have hne : μ {ω : Ωp | φ ω i = 1} ≠ ⊤ := measure_ne_top μ _
    have hcompl : {ω : Ωp | φ ω i = -1} = {ω : Ωp | φ ω i = 1}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      constructor
      · intro h h1
        rw [h] at h1
        norm_num at h1
      · intro h
        rcases hφ_rad i ω with h1 | h1
        · exact absurd h1 h
        · exact h1
    rw [hcompl, measure_compl hmeas1 hne, measure_univ, htrue i]
    norm_num
  have hhalf : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    have h := ENNReal.add_halves (1 : ℝ≥0∞)
    simpa using h
  have hpart : ∀ (i : ι) (A : Set ℝ), MeasurableSet A →
      μ ((fun ω => φ ω i) ⁻¹' A)
        = (if (1 : ℝ) ∈ A then (1 / 2 : ℝ≥0∞) else 0) +
          (if (-1 : ℝ) ∈ A then (1 / 2 : ℝ≥0∞) else 0) := by
    intro i A hA
    by_cases h1 : (1 : ℝ) ∈ A
    · by_cases h2 : (-1 : ℝ) ∈ A
      · have hsub : (fun ω => φ ω i) ⁻¹' A = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          rcases hφ_rad i ω with hh | hh
          · rw [hh]; exact h1
          · rw [hh]; exact h2
        rw [hsub, measure_univ, if_pos h1, if_pos h2]
        exact hhalf.symm
      · have hsub : (fun ω => φ ω i) ⁻¹' A = {ω : Ωp | φ ω i = 1} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          constructor
          · intro h
            rcases hφ_rad i ω with hh | hh
            · exact hh
            · exact absurd (hh ▸ h) h2
          · intro h
            rw [h]
            exact h1
        rw [hsub, htrue i, if_pos h1, if_neg h2]
        norm_num
    · by_cases h2 : (-1 : ℝ) ∈ A
      · have hsub : (fun ω => φ ω i) ⁻¹' A = {ω : Ωp | φ ω i = -1} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          constructor
          · intro h
            rcases hφ_rad i ω with hh | hh
            · exact absurd (hh ▸ h) h1
            · exact hh
          · intro h
            rw [h]
            exact h2
        rw [hsub, hfalse i, if_neg h1, if_pos h2]
        norm_num
      · have hsub : (fun ω => φ ω i) ⁻¹' A = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro h
          rcases hφ_rad i ω with hh | hh
          · exact h1 (hh ▸ h)
          · exact h2 (hh ▸ h)
        rw [hsub, measure_empty, if_neg h1, if_neg h2]
        norm_num
  have hmeas_g : Measurable (fun ω : Ωp => fun i => φ ω i) := measurable_pi_iff.mpr hφ_meas
  have hK_aemeas : AEMeasurable (fun ω : Ωp => ((fun i => φ ω i), Y ω)) μ := by
    have hm : Measurable (fun ω : Ωp => ((fun i => φ ω i), Y ω)) := by fun_prop
    exact hm.aemeasurable
  have hsum_measure : ∀ m : (ι → Bool) → Measure ((ι → ℝ) × Ωy),
      Measure.sum m = ∑ s, m s := by
    intro m
    ext A hA
    simp [Measure.finset_sum_apply]
  have hsum_measure_pi : ∀ m : (ι → Bool) → Measure (ι → ℝ),
      Measure.sum m = ∑ s, m s := by
    intro m
    ext A hA
    simp [Measure.finset_sum_apply]
  have hBoxC : ∀ s : ι → Set ℝ, (∀ i, MeasurableSet (s i)) →
      C (Set.univ.pi s)
        = ∏ i, ((if (1 : ℝ) ∈ s i then (1 / 2 : ℝ≥0∞) else 0) +
          (if (-1 : ℝ) ∈ s i then (1 / 2 : ℝ≥0∞) else 0)) := by
    intro s hs
    have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    set g : ι → Finset Bool :=
      fun i => Finset.univ.filter (fun b : Bool => repeatedMeasuresRademacherSign b ∈ s i) with hg
    have hmem : ∀ t : ι → Bool, (v t ∈ Set.univ.pi s) ↔ ∀ i, t i ∈ g i := by
      intro t
      rw [Set.mem_univ_pi]
      constructor
      · intro h i
        simp only [hg, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h i
      · intro h i
        have hi := h i
        simpa only [hg, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hcount : (∑ t : ι → Bool, (if ∀ i, t i ∈ g i then (1 : ℝ≥0∞) else 0))
        = ((Fintype.piFinset g).card : ℝ≥0∞) := by
      have h1 : (∑ t : ι → Bool, (if ∀ i, t i ∈ g i then (1 : ℝ≥0∞) else 0))
          = ∑ t : ι → Bool, (if t ∈ Fintype.piFinset g then (1 : ℝ≥0∞) else 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [Fintype.mem_piFinset]
      rw [h1, ← Finset.sum_filter]
      have hS : (Finset.univ.filter (fun t : ι → Bool => t ∈ Fintype.piFinset g))
          = Fintype.piFinset g := by
        ext t
        simp
      rw [hS, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hterm : ∀ t : ι → Bool,
        (Measure.dirac (v t)) (Set.univ.pi s) = (if ∀ i, t i ∈ g i then (1 : ℝ≥0∞) else 0) := by
      intro t
      rw [Measure.dirac_apply' (v t) hbox]
      simp only [Set.indicator, Pi.one_apply]
      by_cases h : v t ∈ Set.univ.pi s
      · rw [if_pos h, if_pos ((hmem t).mp h)]
      · rw [if_neg h, if_neg (fun hc => h ((hmem t).mpr hc))]
    have hcard : ∀ i : ι, ((g i).card : ℝ≥0∞)
        = (if (1 : ℝ) ∈ s i then (1 : ℝ≥0∞) else 0) +
          (if (-1 : ℝ) ∈ s i then (1 : ℝ≥0∞) else 0) := by
      intro i
      by_cases h1 : (1 : ℝ) ∈ s i <;> by_cases h2 : (-1 : ℝ) ∈ s i
      · have hgc : g i = {true, false} := by
          ext b
          cases b <;> simp [hg, repeatedMeasuresRademacherSign, h1, h2]
        rw [hgc, if_pos h1, if_pos h2]
        norm_num
      · have hgc : g i = {true} := by
          ext b
          cases b <;> simp [hg, repeatedMeasuresRademacherSign, h1, h2]
        rw [hgc, if_pos h1, if_neg h2]
        norm_num
      · have hgc : g i = {false} := by
          ext b
          cases b <;> simp [hg, repeatedMeasuresRademacherSign, h1, h2]
        rw [hgc, if_neg h1, if_pos h2]
        norm_num
      · have hgc : g i = ∅ := by
          ext b
          cases b <;> simp [hg, repeatedMeasuresRademacherSign, h1, h2]
        rw [hgc, if_neg h1, if_neg h2]
        norm_num
    have hfac : ∀ i : ι, (1 / 2 : ℝ≥0∞) * ((g i).card : ℝ≥0∞)
        = (if (1 : ℝ) ∈ s i then (1 / 2 : ℝ≥0∞) else 0) +
          (if (-1 : ℝ) ∈ s i then (1 / 2 : ℝ≥0∞) else 0) := by
      intro i
      rw [hcard i]
      by_cases h1 : (1 : ℝ) ∈ s i <;> by_cases h2 : (-1 : ℝ) ∈ s i
      · simp [h1, h2, mul_add]
      · simp [h1, h2, mul_add]
      · simp [h1, h2, mul_add]
      · simp [h1, h2, mul_add]
    have haprod : a = ∏ i : ι, (1 / 2 : ℝ≥0∞) := by
      have hB : Fintype.card Bool = 2 := Fintype.card_bool
      have hkey : (1 / 2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞)⁻¹ := by simp
      rw [ha, Fintype.card_fun, hB, Nat.cast_pow, Finset.prod_const, Finset.card_univ, hkey,
        ENNReal.inv_pow]
    have hboxval : C (Set.univ.pi s) = a * ((Fintype.piFinset g).card : ℝ≥0∞) := by
      rw [hC, Measure.smul_apply, hsum_measure_pi]
      congr 1
      rw [Measure.finset_sum_apply]
      exact Eq.trans (Finset.sum_congr rfl (fun t _ => hterm t)) hcount
    rw [hboxval, haprod, Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hfac i)
  have hCmap : Measure.map (fun ω : Ωp => fun i => φ ω i) μ = C := by
    have hpi : Measure.map (fun ω : Ωp => fun i => φ ω i) μ
        = Measure.pi (fun i => Measure.map (fun ω : Ωp => φ ω i) μ) := by
      have := (iIndepFun_iff_map_fun_eq_pi_map (μ := μ)
        (f := fun i (ω : Ωp) => φ ω i) (fun i => (hφ_meas i).aemeasurable)).mp hφ_ind
      simpa using this
    rw [hpi]
    refine Measure.pi_eq (μ' := C) ?_
    intro s hs
    rw [hBoxC s hs]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Measure.map_apply (hφ_meas i) (hs i), hpart i (s i) (hs i)]
  have hpair : Measure.map (fun ω : Ωp => ((fun i => φ ω i), Y ω)) μ
      = (Measure.map (fun ω : Ωp => fun i => φ ω i) μ).prod ν := by
    have hind : (fun ω : Ωp => fun i => φ ω i) ⟂ᵢ[μ] Y := h_indep
    have := Statlib.HypothesisTesting.indepFun_map_pair (P := μ)
      (X := fun ω : Ωp => fun i => φ ω i) (Y := Y) hmeas_g.aemeasurable hY.aemeasurable hind
    simpa [← hν] using this
  have hCprod : C.prod ν
      = a • Measure.sum (fun s : ι → Bool => (Measure.dirac (v s)).prod ν) := by
    rw [hC, Measure.prod_smul_left, Measure.prod_sum_left]
  have hTs_aemeas : ∀ s : ι → Bool, AEMeasurable (fun ω : Ωp => (v s, Y ω)) μ := fun s => by
    have hm : Measurable (fun ω : Ωp => (v s, Y ω)) := by fun_prop
    exact hm.aemeasurable
  have hdirac : ∀ s : ι → Bool,
      (Measure.dirac (v s)).prod ν = Measure.map (fun ω : Ωp => (v s, Y ω)) μ := by
    intro s
    rw [Measure.dirac_prod, hν, Measure.map_map]
    · simp [Function.comp_def]
    · fun_prop
    · exact hY
  have hfin : ∀ s : ι → Bool, Integrable (Function.uncurry Ψ) ((Measure.dirac (v s)).prod ν) := by
    intro s
    rw [hdirac s]
    exact (integrable_map_measure hΨ.aestronglyMeasurable (hTs_aemeas s)).mpr (h_int_pattern s)
  have hmain' : ∫ ω, Function.uncurry Ψ ((fun i => φ ω i), Y ω) ∂μ
      = a.toReal * ∑ s : ι → Bool, ∫ ω, Function.uncurry Ψ (v s, Y ω) ∂μ := by
    calc ∫ ω, Function.uncurry Ψ ((fun i => φ ω i), Y ω) ∂μ
        = ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
            ∂(Measure.map (fun ω : Ωp => ((fun i => φ ω i), Y ω)) μ) :=
          (integral_map hK_aemeas hΨ.aestronglyMeasurable).symm
      _ = ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
            ∂((Measure.map (fun ω : Ωp => fun i => φ ω i) μ).prod ν) := by rw [hpair]
      _ = ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z ∂(C.prod ν) := by rw [hCmap]
      _ = ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
            ∂(a • Measure.sum (fun s : ι → Bool => (Measure.dirac (v s)).prod ν)) := by rw [hCprod]
      _ = a.toReal * ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
            ∂(Measure.sum (fun s : ι → Bool => (Measure.dirac (v s)).prod ν)) := by
          rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
      _ = a.toReal * ∑ s : ι → Bool, ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
            ∂((Measure.dirac (v s)).prod ν) := by
          have h1 : ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
                ∂(Measure.sum (fun s : ι → Bool => (Measure.dirac (v s)).prod ν))
              = ∑ s : ι → Bool, ∫ z : (ι → ℝ) × Ωy, Function.uncurry Ψ z
                ∂((Measure.dirac (v s)).prod ν) := by
            rw [hsum_measure (fun s : ι → Bool => (Measure.dirac (v s)).prod ν)]
            rw [MeasureTheory.integral_finset_sum_measure]
            exact fun s _ => hfin s
          rw [h1]
      _ = a.toReal * ∑ s : ι → Bool, ∫ ω, Function.uncurry Ψ (v s, Y ω) ∂μ := by
          congr 1
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [hdirac s]
          exact integral_map (hTs_aemeas s) hΨ.aestronglyMeasurable
  have hmain : ∫ ω, Ψ (fun i => φ ω i) (Y ω) ∂μ
      = a.toReal * ∑ s : ι → Bool,
          ∫ ω, Ψ (fun i => repeatedMeasuresRademacherSign (s i)) (Y ω) ∂μ := by
    simpa [Function.uncurry, Function.comp_def] using hmain'
  have haval : a.toReal = (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    rw [ha]
    simp [ENNReal.toReal_inv]
  rw [hmain, haval]
  /- @proof-region region.target-node.session.19c924ab98269dd3 end -/

end
end Statlib.Imported

