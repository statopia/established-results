import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_1692925321_e7dc8d24_76842e72
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_d0399619313e45819125
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_f73a504db8e9454db3de

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7



open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem wishart_d5_resolvent_center_eq_325499f5 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b)
    (N P : ℕ → ℕ)
    (hNpos : ∀ k : ℕ, 0 < N k) (hPpos : ∀ k : ℕ, 0 < P k)
    (hNinf : Tendsto N atTop atTop) (hPinf : Tendsto P atTop atTop)
    (hRatio : Tendsto (fun k : ℕ => (P k : ℝ) / (N k : ℝ)) atTop (𝓝 c))
    (E : (k : ℕ) → Ω → Matrix (Fin (N k)) (Fin (P k)) ℝ)
    (hEmeas : ∀ k : ℕ, Measurable (E k))
    (hE : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (N k) × Fin (P k)) (ω : Ω) => E k ω ij.1 ij.2) μ ∧
      ∀ (i : Fin (N k)) (j : Fin (P k)),
        Measure.map (fun ω : Ω => E k ω i j) μ = gaussianReal 0 1)
    (beta : (k : ℕ) → Fin (P k) → ℝ)
    (hBetaLim : Tendsto (fun k : ℕ => dotProduct (beta k) (beta k)) atTop (𝓝 b)),
    ∀ kappa : ℝ, 0 < kappa →
      PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.f1
        kappa c = Mediation31.f1 kappa c := by
  /- @proof-region region.target-node.session.246cba1139c6050d begin -/
  intro Ω _ μ _ c b hc hb N P hNpos hPpos hNinf hPinf hRatio E hEmeas hE beta hBetaLim kappa hk
  let a : ℕ → ℝ := fun k => dotProduct (beta k) (beta k)
  let F : ℕ → ℝ := fun k => Mediation31.finiteF1 (P k) (N k) kappa
  let Q : ℕ → Ω → ℝ := fun k ω =>
    dotProduct (beta k) (((((N k : ℝ)⁻¹ • ((E k ω).transpose * E k ω)) +
      kappa • (1 : Matrix (Fin (P k)) (Fin (P k)) ℝ))⁻¹).mulVec (beta k))
  let X : ℕ → Ω → ℝ := fun k ω => Real.sqrt (P k : ℝ) * (Q k ω - F k * a k)
  let L := PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.f1 kappa c
  have hcenter := finite_center_stability_e7dc8d24 kappa c P N hk hc hPpos hNpos hPinf hRatio
  have hF : Tendsto F atTop (𝓝 (Mediation31.f1 kappa c)) := hcenter.2.1
  have hD2 := PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.paper_7e4fa6bee9994a13855d532e82307589
    μ N P E beta beta c b b b kappa hNpos hPpos hNinf hc hRatio hEmeas
    (fun k => (hE k).1) (fun k => (hE k).2) hb hb hBetaLim hBetaLim hBetaLim hk
  have hX : ∃ ν : ProbabilityMeasure ℝ, Mediation31.ConvergesInLaw μ X ν := by
    refine Exists.intro ?_ ?_
    rotate_left
    convert hD2.2 using 1
    funext k ω
    change Real.sqrt (P k : ℝ) * (Q k ω - F k * a k) = _
    have he := (hcenter.1 k).1
    change F k = _ at he
    rw [he]
  have ha : Tendsto a atTop (𝓝 b) := hBetaLim
  have haBound : ∃ C, ∀ k, a k ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto a ha).bddAbove
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  have hD5 := (PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.paper_a4a7bcc5340e4e499c8f263cf64a53f0
    μ N P hNpos hPpos hNinf c hc hRatio E hEmeas hE beta beta haBound haBound).2 kappa hk
  have hQ5 : TendstoInMeasure μ (fun k ω => Q k ω - L * a k) atTop (fun _ => 0) := by
    exact hD5.1
  have hTail (δ : ENNReal) (hδ : 0 < δ) : ∃ R : ℝ, ∀ k,
      μ {ω | R ≤ |X k ω|} ≤ δ := by
    obtain ⟨ν, hXm, hXlim⟩ := hX
    let laws : ℕ → ProbabilityMeasure ℝ := fun k =>
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (hXm k)
    have ht := Statlib.StatFoundation.Convergence.isTightMeasureSet_range_toMeasure_of_tendsto_probabilityMeasure
      (μs := laws) hXlim
    obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht δ hδ
    obtain ⟨R₀, hR₀⟩ := (hK.image continuous_abs).bddAbove
    refine ⟨R₀ + 1, fun k => ?_⟩
    have heq : (laws k : Measure ℝ) Kᶜ = μ (X k ⁻¹' Kᶜ) := by
      dsimp only [laws]
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_apply_of_aemeasurable (hXm k) hK.isClosed.measurableSet.compl
    calc
      μ {ω | R₀ + 1 ≤ |X k ω|} ≤ μ (X k ⁻¹' Kᶜ) := by
        apply measure_mono
        intro ω hω hmem
        have hle : |X k ω| ≤ R₀ := hR₀ ⟨X k ω, hmem, rfl⟩
        change R₀ + 1 ≤ |X k ω| at hω
        linarith
      _ = (laws k : Measure ℝ) Kᶜ := heq.symm
      _ ≤ δ := hmass _ ⟨k, rfl⟩
  change L = Mediation31.f1 kappa c
  by_contra hne
  let M := Mediation31.f1 kappa c
  let ε : ℝ := |(L - M) * b| / 4
  have hε : 0 < ε := by
    dsimp only [ε]
    have hn : (L - M) * b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hb.ne'
    positivity
  have hdet : ∀ᶠ k in atTop, 2 * ε < |(L - F k) * a k| := by
    have ht : Tendsto (fun k => (L - F k) * a k) atTop (𝓝 ((L - M) * b)) :=
      (tendsto_const_nhds.sub hF).mul ha
    apply ht.abs.eventually_const_lt
    dsimp only [ε] at hε ⊢
    linarith
  let δ : ENNReal := ENNReal.ofReal (1 / 4)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by norm_num)
  have h5tail : ∀ᶠ k in atTop, μ {ω | ε ≤ |Q k ω - L * a k|} ≤ δ := by
    have ht := tendstoInMeasure_iff_norm.mp hQ5 ε hε
    simp only [sub_zero, Real.norm_eq_abs] at ht
    exact ENNReal.tendsto_nhds_zero.mp ht δ hδ
  obtain ⟨R, hR⟩ := hTail δ hδ
  have hsqrt : Tendsto (fun k => Real.sqrt (P k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hPinf)
  have h2tail : ∀ᶠ k in atTop, μ {ω | ε ≤ |Q k ω - F k * a k|} ≤ δ := by
    filter_upwards [hsqrt.eventually_ge_atTop (R / ε)] with k hkR
    refine (measure_mono ?_).trans (hR k)
    intro ω hω
    change ε ≤ |Q k ω - F k * a k| at hω
    change R ≤ |Real.sqrt (P k : ℝ) * (Q k ω - F k * a k)|
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      R ≤ Real.sqrt (P k : ℝ) * ε := (div_le_iff₀ hε).mp hkR
      _ ≤ Real.sqrt (P k : ℝ) * |Q k ω - F k * a k| :=
        mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _)
  obtain ⟨k, hkdet, hk2, hk5⟩ := (hdet.and (h2tail.and h5tail)).exists
  let A : Set Ω := {ω | ε ≤ |Q k ω - F k * a k|}
  let B : Set Ω := {ω | ε ≤ |Q k ω - L * a k|}
  have hcover : Set.univ ⊆ A ∪ B := by
    intro ω _
    by_contra hnot
    have hA : ¬ ε ≤ |Q k ω - F k * a k| := fun h => hnot (Or.inl h)
    have hB : ¬ ε ≤ |Q k ω - L * a k| := fun h => hnot (Or.inr h)
    have htri := abs_sub_le (L * a k) (Q k ω) (F k * a k)
    rw [← sub_mul, abs_sub_comm (L * a k) (Q k ω)] at htri
    linarith [lt_of_not_ge hA, lt_of_not_ge hB]
  have hbad : (1 : ENNReal) ≤ δ + δ := calc
    1 = μ Set.univ := IsProbabilityMeasure.measure_univ.symm
    _ ≤ μ (A ∪ B) := measure_mono hcover
    _ ≤ μ A + μ B := measure_union_le A B
    _ ≤ _ := add_le_add hk2 hk5
  dsimp only [δ] at hbad
  have hnonneg : 0 ≤ (1 / 4 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_add hnonneg hnonneg, ← ENNReal.ofReal_one] at hbad
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnonneg hnonneg)).mp hbad
  norm_num at hreal
  /- @proof-region region.target-node.session.246cba1139c6050d end -/

end Statlib.Imported

