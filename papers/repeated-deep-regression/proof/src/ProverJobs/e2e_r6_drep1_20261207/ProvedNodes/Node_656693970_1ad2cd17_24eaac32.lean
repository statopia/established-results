import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1331615604_23f8117c_7d7d6275
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2371947732_63985020_3d89e0ef
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2403299591_8c593ac4_3e50a9fc
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_554151898_2e3674fd_2817ee52
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_6969372125f7458d8aaa

namespace PaperProofTasks.e2e_r6_drep1_20261207





open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_656693970_1ad2cd17 : ∀ (c803 c804 : ℝ),
    ∃ Keps : ℝ, 0 < Keps ∧
      ∀ (d : ℕ) (Ωs : Set (Fin d → ℝ)),
        Ωs ⊆ unitCubeSet d →
        MeasurableSet Ωs →
        ∀ (Px : Measure Ωs), IsProbabilityMeasure Px →
          Px ≪ Measure.comap (Subtype.val : Ωs → (Fin d → ℝ))
                  ((volume : Measure (Fin d → ℝ)).restrict Ωs) →
          ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → 2 ≤ n * m →
            ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp), IsProbabilityMeasure μ →
              ∀ (f0 : Ωs → ℝ) (𝓕 : FunctionClass Ωs) (b1 b2 b3 rstar : ℝ) (φ : ℝ → ℝ)
                (X : Ωp → Fin n → Fin m → Ωs) (U : Ωp → Fin n → Ωs → ℝ)
                (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ)
                (fhat : Ωp → Ωs → ℝ),
                RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0 →
                SupNormBoundAssumption 𝓕 f0 b1 →
                IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X →
                IsEmpiricalRiskMinimizer Y X 𝓕 fhat →
                Measurable f0 →
                IsMeasurableClass 𝓕 →
                HasCountablePointwiseDenseSubclass 𝓕 →
                Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ →
                Measurable (fun p : Ωp × Ωs => fhat p.1 p.2) →
                |((n : ℝ) * (m : ℝ))⁻¹ *
                    (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
                      ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)|
                  ≤ ((1 : ℝ) / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
                    + Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                        (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
  /- @proof-region region.target-node.session.3dc6456fd713afc2 begin -/
  intro c803 c804
  obtain ⟨c8, c9, hc8, hc9, hleaf⟩ :=
    PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.paper_f9594dd6298f4f5f80ad99dbefb1ae52
  refine ⟨4 * max c8 0 + (max c9 0 + 4) * (1 + (1 / Real.log 2) ^ 2), ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (0 : ℝ) ≤ 4 * max c8 0 := by
      have := le_max_right c8 (0 : ℝ)
      linarith
    have h2 : (0 : ℝ) < (max c9 0 + 4) * (1 + (1 / Real.log 2) ^ 2) := by
      have hpos : (0 : ℝ) < 1 + (1 / Real.log 2) ^ 2 := by positivity
      have h4 : (0 : ℝ) < max c9 0 + 4 := by
        have := le_max_right c9 (0 : ℝ)
        linarith
      exact mul_pos h4 hpos
    linarith
  intro d Ωs hΩsub hΩmeas Px hPx hPxabs n m hn hm hnm
  intro Ωp inst μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y fhat
  intro hmodel hsup hfix herm hf0 hclass hPSD hint hfhatmeas
  have hmodel0 := hmodel
  obtain ⟨-, -, hXmeas, -, -, -, -, -, -, -, -, -, -, -, hb2, -, -, -, -, -, hεmeas, -, -,
    hb3, hεexp_int, hεexp_le, hεzero, -⟩ := hmodel
  have hb1 : 0 < b1 := hsup.1
  have hrstar : 0 < rstar := hfix.1
  have hmodel' : PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.RepeatedMeasurementsModel
      μ Px b2 b3 X U ε Y f0 :=
    statopia_math_node_554151898_2e3674fd μ Px b2 b3 X U ε Y f0 hmodel0
  have hbridge := statopia_math_node_2371947732_63985020 Px 𝓕 f0 b1 rstar φ μ hμ X
  have hfix' : PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.IsRademacherFixedPoint
      μ Px 𝓕 f0 b1 rstar φ X := by
    obtain ⟨hsub, hφ, hmain⟩ := hbridge.2 hfix
    refine ⟨hsub, hφ, ?_⟩
    intro r hr
    have hpaper :
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.localizedRademacherAverageFinite
            μ Px 𝓕 f0 (b1 ^ 2 * r) X
          = Statlib.Imported.localizedRademacherExpectation μ Px 𝓕 f0 (b1 ^ 2 * r) X := by
      rw [hbridge.1 (b1 ^ 2 * r)]
      simp only [PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.localizedRademacherAverageFinite,
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.finiteSubclassRademacherSup]
      apply iSup_congr
      intro Fs
      by_cases h : Fs.1.Nonempty
      · simp only [dif_pos h,
          PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.repeatedMeasuresRademacherSign,
          repeatedMeasuresRademacherSign]
      · simp only [dif_neg h, Finset.sum_const_zero, mul_zero]
    rw [hpaper, hbridge.1 (b1 ^ 2 * r)]
    exact hmain r hr
  have hnmR : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm
    have hcast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by push_cast; ring
    linarith [hcast ▸ h2]
  have hβ : (0 : ℝ) ≤ 2 * b3 * Real.log ((n : ℝ) * (m : ℝ)) := by
    have := Real.log_nonneg hnmR
    nlinarith [hb3]
  have htail := fun (t : ℝ) (ht : 0 ≤ t) =>
    hleaf d Ωs hΩsub hΩmeas Px hPx hPxabs n m hn hm μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y fhat
      hmodel' hsup hfix' herm hf0 hclass hPSD (by simpa only [integratedSquaredError] using hint)
      hb1 hb2 hb3 hrstar (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) t hβ ht
  have hb1 : 0 < b1 := hsup.1
  have hrstar : 0 < rstar := hfix.1
  have hΨb : ∀ (ω : Ωp) (x : Ωs), |fhat ω x - f0 x| ≤ 2 * b1 := by
    intro ω x
    have h1 : |fhat ω x| ≤ b1 := hsup.2.2 (fhat ω) (herm ω).1 x
    have h2 : |f0 x| ≤ b1 := hsup.2.1 x
    have h3 := abs_sub (fhat ω x) (f0 x)
    linarith
  have hpair : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω : Ωp => (ω, X ω i j)) :=
    fun i j => Measurable.prodMk measurable_id (hXmeas i j)
  have hΨmeas : ∀ (i : Fin n) (j : Fin m),
      Measurable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) := by
    intro i j
    exact (hfhatmeas.comp (hpair i j)).sub (hf0.comp (hXmeas i j))
  have htrunc_meas (c : ℝ) :
      Measurable (fun z : ℝ => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise c z) := by
    have hs1 : MeasurableSet {z : ℝ | |z| ≤ c} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hs2 : MeasurableSet {z : ℝ | c < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hind1 : Measurable (fun z : ℝ => if |z| ≤ c then (1 : ℝ) else 0) :=
      Measurable.ite hs1 measurable_const measurable_const
    have hind2 : Measurable (fun z : ℝ => if |z| > c then (1 : ℝ) else 0) :=
      Measurable.ite hs2 measurable_const measurable_const
    have hsign_meas : Measurable (fun z : ℝ => z.sign) := by
      have h1 : MeasurableSet {z : ℝ | 0 < z} := measurableSet_lt measurable_const measurable_id
      have h2 : MeasurableSet {z : ℝ | z < 0} := measurableSet_lt measurable_id measurable_const
      unfold Real.sign
      exact Measurable.ite h2 measurable_const (Measurable.ite h1 measurable_const measurable_const)
    unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
    exact (measurable_id.mul hind1).add ((Measurable.mul hsign_meas measurable_const).mul hind2)
  have hStat_meas :
      Measurable (fun ω => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω) := by
    unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ (fun i _ => ?_)
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact (((htrunc_meas _).comp (hεmeas i j)).sub measurable_const).mul (hΨmeas i j)
  have hcf_meas : Measurable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) := by
    haveI : IsProbabilityMeasure Px := hPx
    have h3 : Measurable (fun p : Ωp × Ωs => (fhat p.1 p.2 - f0 p.2) ^ 2) := by
      have h2 : Measurable (fun p : Ωp × Ωs => fhat p.1 p.2 - f0 p.2) :=
        hfhatmeas.sub (hf0.comp measurable_snd)
      simpa only [pow_two] using Measurable.mul h2 h2
    exact (StronglyMeasurable.integral_prod_right
      (f := fun (ω : Ωp) (x : Ωs) => (fhat ω x - f0 x) ^ 2)
      (by simpa [Function.uncurry] using h3.stronglyMeasurable)).measurable
  haveI : IsProbabilityMeasure μ := hμ
  have hεint : ∀ (i : Fin n) (j : Fin m), Integrable (fun ω => ε ω i j) μ := by
    have h := hmodel0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h22, _, _, _, _, _, _⟩ := h
    exact h22
  have hεmean : ∀ (i : Fin n) (j : Fin m), ∫ ω, ε ω i j ∂μ = 0 := by
    have h := hmodel0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h23, _, _, _, _, _⟩ := h
    exact h23
  have hNpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by linarith
  have hsign_desc : ∀ z : ℝ,
      Real.sign z = if z < 0 then (-1 : ℝ) else if 0 < z then (1 : ℝ) else 0 := by
    intro z
    unfold Real.sign
    rfl
  have htrunc_eq : ∀ (c z : ℝ),
      PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise c z
        = Real.sign z * min |z| c := by
    intro c z
    unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
    rw [hsign_desc z]
    rcases lt_trichotomy z 0 with hneg | hzero | hpos
    · rw [if_pos hneg, abs_of_neg hneg]
      by_cases hc : -z ≤ c
      · rw [if_pos hc, if_neg (by linarith), min_eq_left hc]
        ring
      · rw [if_neg hc, if_pos (by linarith), min_eq_right (by linarith)]
        ring
    · subst hzero
      simp
    · rw [if_neg (by linarith : ¬ z < 0), if_pos hpos, abs_of_pos hpos]
      by_cases hc : z ≤ c
      · rw [if_pos hc, if_neg (by linarith), min_eq_left hc]
        ring
      · rw [if_neg hc, if_pos (by linarith), min_eq_right (by linarith)]
        ring
  have hsign_abs : ∀ z : ℝ, |Real.sign z| ≤ 1 := by
    intro z
    rw [hsign_desc z]
    split_ifs <;> norm_num
  have habs_trunc : ∀ (c z : ℝ), 0 ≤ c →
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise c z| ≤ c := by
    intro c z hc
    rw [htrunc_eq c z, abs_mul]
    calc |Real.sign z| * |min |z| c| ≤ 1 * c := by
          refine mul_le_mul (hsign_abs z) ?_ (abs_nonneg _) (by norm_num)
          rw [abs_of_nonneg (le_min (abs_nonneg z) hc)]
          exact min_le_right _ _
      _ = c := by ring
  have hres : ∀ (i : Fin n) (j : Fin m),
      ∫ ω, |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
          (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| ∂μ
        ≤ 2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3) := by
    intro i j
    have h := statopia_math_node_2403299591_8c593ac4 (μ := μ) (Z := fun ω => ε ω i j) (B := b3)
      (beta := (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))))
      (hεmeas i j) hb3 (hεexp_int i j) (fun _ => hεexp_le i j) (fun h0 => hεzero h0 i j) hβ
    simpa only [htrunc_eq] using h
  have hmul_bdd : ∀ (Z : Ωp → ℝ) (g : Ωp → ℝ) (C : ℝ), 0 ≤ C → Integrable Z μ →
      Measurable g → (∀ ω, |g ω| ≤ C) → Integrable (fun ω => Z ω * g ω) μ := by
    intro Z g C hC hZ hgm hgb
    have h1 : Integrable (fun ω => C * |Z ω|) μ := hZ.abs.const_mul C
    refine h1.mono' (hZ.aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z ω| * |g ω| ≤ |Z ω| * C := mul_le_mul_of_nonneg_left (hgb ω) (abs_nonneg _)
      _ = C * |Z ω| := by ring
  have hΨint : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) μ := by
    intro i j
    refine Integrable.of_bound (hΨmeas i j).aestronglyMeasurable (2 * b1) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hΨb ω (X ω i j)
  have hE_bound : ∀ (i : Fin n) (j : Fin m),
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j|
        ≤ 2 * b3 * Real.log ((n : ℝ) * (m : ℝ)) := by
    intro i j
    show |∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
        (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) ∂μ|
      ≤ 2 * b3 * Real.log ((n : ℝ) * (m : ℝ))
    calc |∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) ∂μ|
        ≤ ∫ ω, |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ∂μ := by
          refine integral_mono ?_ (integrable_const _) (fun ω => habs_trunc _ _ hβ)
          exact (Integrable.of_bound ((htrunc_meas _).comp (hεmeas i j)).aestronglyMeasurable _
            (by filter_upwards with ω; rw [Real.norm_eq_abs]; exact habs_trunc _ _ hβ)).abs
      _ = 2 * b3 * Real.log ((n : ℝ) * (m : ℝ)) := by simp
  have hIntT : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
          (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
        * (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    have h := hmul_bdd (fun ω => fhat ω (X ω i j) - f0 (X ω i j))
      (fun ω => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
        (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
      (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) hβ (hΨint i j)
      ((htrunc_meas _).comp (hεmeas i j)) (fun ω => habs_trunc _ _ hβ)
    simpa only [mul_comm] using h
  have hIntE : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
        * (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    have h := hmul_bdd (fun ω => fhat ω (X ω i j) - f0 (X ω i j))
      (fun _ => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j| (abs_nonneg _) (hΨint i j)
      measurable_const (fun _ => le_refl _)
    simpa only [mul_comm] using h
  have hIntCE : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
          (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
        - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
        * (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    have h := (hIntT i j).sub (hIntE i j)
    simpa only [sub_mul] using h
  have hinterE : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    exact hmul_bdd (fun ω => ε ω i j) (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) (2 * b1)
      (by linarith) (hεint i j) (hΨmeas i j) (fun ω => hΨb ω (X ω i j))
  have hIntR : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
          (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
        * (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    have h := (hinterE i j).sub (hIntT i j)
    simpa only [sub_mul] using h
  have hsum_int : ∀ (g : Ωp → Fin n → Fin m → ℝ), (∀ i j, Integrable (fun ω => g ω i j) μ) →
      ∫ ω, ∑ i, ∑ j, g ω i j ∂μ = ∑ i, ∑ j, ∫ ω, g ω i j ∂μ := by
    intro g hg
    have hfun : (fun ω => ∑ p : Fin n × Fin m, g ω p.1 p.2) = fun ω => ∑ i, ∑ j, g ω i j := by
      funext ω
      exact Fintype.sum_prod_type (f := fun p : Fin n × Fin m => g ω p.1 p.2)
    rw [← hfun, integral_finset_sum Finset.univ (fun p _ => hg p.1 p.2)]
    exact Fintype.sum_prod_type (f := fun p : Fin n × Fin m => ∫ ω, g ω p.1 p.2 ∂μ)
  have hIntStat : ∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω ∂μ
      = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i, ∑ j, ∫ ω,
          (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
          * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ := by
    unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
    rw [integral_const_mul]
    congr 1
    exact hsum_int _ hIntCE
  have hTruncInt : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
        (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)) μ := by
    intro i j
    refine Integrable.of_bound ((htrunc_meas _).comp (hεmeas i j)).aestronglyMeasurable
      (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact habs_trunc _ _ hβ
  have hResInt : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
        (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)) μ :=
    fun i j => (hεint i j).sub (hTruncInt i j)
  have hEsharp : ∀ (i : Fin n) (j : Fin m),
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j|
        ≤ 2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3) := by
    intro i j
    have hval : PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
        = ∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) - ε ω i j) ∂μ := by
      show ∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) ∂μ
          = ∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) - ε ω i j) ∂μ
      rw [integral_sub (hTruncInt i j) (hεint i j), hεmean i j, sub_zero]
    rw [hval]
    calc |∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) - ε ω i j) ∂μ|
        ≤ ∫ ω, |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) - ε ω i j| ∂μ :=
          abs_integral_le_integral_abs
      _ = ∫ ω, |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| ∂μ := by
          congr 1
          funext ω
          exact abs_sub_comm _ _
      _ ≤ 2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3) := hres i j
  have hintsInt : ∀ (i : Fin n) (j : Fin m),
      |∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| ≤ 2 * b1 := by
    intro i j
    calc |∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ ∫ ω, |fhat ω (X ω i j) - f0 (X ω i j)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * b1) ∂μ := by
          refine integral_mono (hΨint i j).abs (integrable_const _) (fun ω => hΨb ω _)
      _ = 2 * b1 := by simp
  have hsum_intg : ∀ (g : Ωp → Fin n → Fin m → ℝ), (∀ i j, Integrable (fun ω => g ω i j) μ) →
      Integrable (fun ω => ∑ i, ∑ j, g ω i j) μ := by
    intro g hg
    have h1 : ∀ i : Fin n, Integrable (fun ω => ∑ j, g ω i j) μ := fun i =>
      MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => hg i j)
    exact MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => h1 i)
  have hsum_add : ∀ (f g : Fin n → Fin m → ℝ),
      (∑ i, ∑ j, (f i j + g i j)) = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, g i j) := by
    intro f g
    simp only [Finset.sum_add_distrib]
  have hsum_sub : ∀ (f g : Fin n → Fin m → ℝ),
      (∑ i, ∑ j, (f i j - g i j)) = (∑ i, ∑ j, f i j) - (∑ i, ∑ j, g i j) := by
    intro f g
    simp only [Finset.sum_sub_distrib]
  have hsum2_const : ∀ c : ℝ, (∑ i : Fin n, ∑ j : Fin m, c) = ((n : ℝ) * (m : ℝ)) * c := by
    intro c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcf_eq : ∀ ω : Ωp, integratedSquaredError Px (fhat ω) f0 = ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px :=
    fun ω => rfl
  have hA_nonneg : 0 ≤ c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar := by
    have h2 : (0 : ℝ) ≤ b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg b1, sq_nonneg (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))]
    exact mul_nonneg (mul_nonneg (le_of_lt hc8) h2) (le_of_lt hrstar)
  have hb_nonneg :
      0 ≤ c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)) := by
    have h2 : (0 : ℝ) ≤ b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2 := by
      have h1 : (0 : ℝ) ≤ b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) :=
        mul_nonneg (le_of_lt hb1) hβ
      nlinarith [sq_nonneg b3]
    exact div_nonneg (mul_nonneg (le_of_lt hc9) h2) (le_of_lt hNpos)
  have hstat_bdd : ∀ ω : Ωp,
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        ≤ 4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) := by
    intro ω
    have hpoint : ∀ (i : Fin n) (j : Fin m),
        |(PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j))|
          ≤ 4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) := by
      intro i j
      have h1 : |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j|
          ≤ 2 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) := by
        linarith [abs_sub
          (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
          (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j),
          habs_trunc (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j) hβ, hE_bound i j]
      calc |(PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
              * (fhat ω (X ω i j) - f0 (X ω i j))|
            = |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j|
              * |fhat ω (X ω i j) - f0 (X ω i j)| := abs_mul _ _
        _ ≤ (2 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))) * (2 * b1) :=
            mul_le_mul h1 (hΨb ω (X ω i j)) (abs_nonneg _) (by linarith [hβ])
        _ = 4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) := by ring
    have habs_sum : |∑ i : Fin n, ∑ j : Fin m,
          (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
          * (fhat ω (X ω i j) - f0 (X ω i j))|
        ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))) := by
      calc |∑ i : Fin n, ∑ j : Fin m,
            (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m,
            (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m,
            |(PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j))| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
    unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    refine le_trans (mul_le_mul_of_nonneg_left habs_sum (le_of_lt (inv_pos.mpr hNpos))) ?_
    rw [hsum2_const, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
  haveI : IsProbabilityMeasure μ := this
  have hreal_univ : μ.real Set.univ = 1 := by simp
  have hcfnn : ∀ ω : Ωp, 0 ≤ ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px :=
    fun ω => integral_nonneg (fun x => sq_nonneg _)
  have hZ_meas : Measurable (fun ω : Ωp =>
      max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0) :=
    (hStat_meas.abs.sub
      ((measurable_const : Measurable fun _ : Ωp => (1 : ℝ) / 16).mul hcf_meas)).max measurable_const
  have hZ_nonneg : ∀ ω : Ωp, 0 ≤ max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0 :=
    fun ω => le_max_right _ _
  have hZ_int : Integrable (fun ω : Ωp =>
      max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0) μ := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable
      (4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
    exact le_trans (max_le (by linarith [hcfnn ω]) (abs_nonneg _)) (hstat_bdd ω)
  have hdev : ∀ T : ℝ, 0 ≤ T → μ.real {ω : Ωp |
      c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
        + (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) * T
        < max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
          - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0} ≤ Real.exp (-T) := by
    intro T hT
    have hbT_nonneg :
        0 ≤ (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) * T :=
      mul_nonneg hb_nonneg hT
    have htailT : 1 - Real.exp (-T) ≤ μ.real {ω : Ωp |
        |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
          ≤ 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px
            + c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * T / ((n : ℝ) * (m : ℝ))} := by
      have h := htail T hT
      simpa only [hcf_eq] using h
    have hmeasS : MeasurableSet {ω : Ωp |
        |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
          ≤ 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px
            + c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * T / ((n : ℝ) * (m : ℝ))} := by
      have hm : Measurable (fun ω : Ωp =>
          (1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px
            + c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * T / ((n : ℝ) * (m : ℝ)))
            - |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|) :=
        (((measurable_const.mul hcf_meas).add measurable_const).add measurable_const).sub hStat_meas.abs
      have h := hm (show MeasurableSet (Set.Ici (0 : ℝ)) from measurableSet_Ici)
      convert h using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq, sub_nonneg]
    have hsetEq : {ω : Ωp |
        c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
          + (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) * T
          < max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0}
        = {ω : Ωp |
        |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
          ≤ 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px
            + c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * T / ((n : ℝ) * (m : ℝ))}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      have hbT :
          c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * T / ((n : ℝ) * (m : ℝ))
            = (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) * T := by
        ring
      rw [hbT]
      constructor
      · intro h hle
        rcases lt_max_iff.mp h with h1 | h1
        · linarith
        · linarith
      · intro h
        refine lt_max_iff.mpr (Or.inl ?_)
        linarith
    have hfinal : μ.real {ω : Ωp |
        c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
          + (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) * T
          < max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0} ≤ Real.exp (-T) := by
      rw [hsetEq, measureReal_compl hmeasS, hreal_univ]
      linarith
    exact hfinal
  have hZmain : ∫ ω, max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0 ∂μ
      ≤ c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
        + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)) :=
    statopia_math_node_1331615604_23f8117c μ
      (fun ω => max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
        - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0)
      (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar)
      (c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))
      hZ_meas hZ_int (Filter.Eventually.of_forall hZ_nonneg) hA_nonneg hb_nonneg hdev
  have hstat_le : |∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω ∂μ|
      ≤ 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
        + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
          + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) := by
    have hstat_int : Integrable (fun ω : Ωp => |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
        μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|) μ :=
      Integrable.of_bound hStat_meas.abs.aestronglyMeasurable
        (4 * b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))))
        (Filter.Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hstat_bdd ω))
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω| ∂μ
        ≤ ∫ ω, (max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0
            + 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) ∂μ := by
          refine integral_mono hstat_int (hZ_int.add ((hint.const_mul (1 / 16)))) (fun ω => ?_)
          have h1 := le_max_left (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0
          linarith
      _ = ∫ ω, max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0 ∂μ
            + ∫ ω, 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ :=
          integral_add hZ_int (hint.const_mul (1 / 16))
      _ = ∫ ω, max (|PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω|
            - 1 / 16 * ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) 0 ∂μ
            + 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ := by
          rw [integral_const_mul]
      _ ≤ (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))
            + 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ := by linarith
      _ = 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
            + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
              + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))) := by
          ring
  have hSE_int : ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
        ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
      = ∑ i, ∑ j, ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ :=
    hsum_int _ hinterE
  have hpair_split : ∀ (i : Fin n) (j : Fin m),
      ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
        = (∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
          + (∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
              * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
            + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
              * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)) := by
    intro i j
    have hcongr : ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
        = ∫ ω, ((PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
              * (fhat ω (X ω i j) - f0 (X ω i j))
            + ((ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                  (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
                * (fhat ω (X ω i j) - f0 (X ω i j))
              + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
                * (fhat ω (X ω i j) - f0 (X ω i j)))) ∂μ := by
      congr 1
      funext ω
      ring
    have hBC : Integrable (fun ω => (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
          (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
        * (fhat ω (X ω i j) - f0 (X ω i j))
        + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
          * (fhat ω (X ω i j) - f0 (X ω i j))) μ := (hIntR i j).add (hIntE i j)
    rw [hcongr, integral_add (hIntCE i j) hBC]
    congr 1
    rw [integral_add (hIntR i j) (hIntE i j), integral_const_mul]
  have hsum_split : ∑ i, ∑ j, ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
      = (∑ i, ∑ j, ∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
            - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)
        + (∑ i, ∑ j, (∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
              * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
            + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
              * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)) := by
    calc ∑ i, ∑ j, ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
        = ∑ i, ∑ j, ((∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
              - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
              * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)
          + (∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                  (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
                * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
              + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
                  μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
                * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpair_split i j))
      _ = _ := hsum_add _ _
  have hC1eq : ∑ i, ∑ j, ∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
          - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
          * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
      = ((n : ℝ) * (m : ℝ)) * ∫ ω, PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseErrorCorrelationStatistic
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε X fhat f0 ω ∂μ := by
    rw [hIntStat, mul_inv_cancel_left₀ (ne_of_gt hNpos)]
  have hC1 : |∑ i, ∑ j, ∫ ω, (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)
          - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j)
          * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
      ≤ ((n : ℝ) * (m : ℝ)) * (1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
          + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
            + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))) := by
    rw [hC1eq, abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left hstat_le (le_of_lt hNpos)
  have hrij : ∀ (i : Fin n) (j : Fin m),
      |∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
            (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
          * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by
    intro i j
    calc |∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ ∫ ω, |(ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
            * (fhat ω (X ω i j) - f0 (X ω i j))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * b1 * |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)|) ∂μ := by
          refine integral_mono (hIntR i j).abs ((hResInt i j).abs.const_mul (2 * b1)) (fun ω => ?_)
          rw [abs_mul]
          calc |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)|
                * |fhat ω (X ω i j) - f0 (X ω i j)|
              ≤ |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| * (2 * b1) :=
                mul_le_mul_of_nonneg_left (hΨb ω (X ω i j)) (abs_nonneg _)
            _ = 2 * b1 * |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
                (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| := by ring
      _ = 2 * b1 * ∫ ω, |ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j)| ∂μ := by
          rw [integral_const_mul]
      _ ≤ 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) :=
          mul_le_mul_of_nonneg_left (hres i j) (by linarith)
  have hEij : ∀ (i : Fin n) (j : Fin m),
      |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
          μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
        * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by
    intro i j
    rw [abs_mul]
    calc |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
            μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j|
          * |∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) * (2 * b1) :=
          mul_le_mul (hEsharp i j) (hintsInt i j) (abs_nonneg _)
            (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      _ = 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by ring
  have hC2 : |∑ i, ∑ j, (∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
          + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
            * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ)|
      ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc |∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ
          + PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
            * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ |∫ ω, (ε ω i j - PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncateNoise
              (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) (ε ω i j))
            * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
          + |PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.truncatedNoiseExpectation
              μ (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ε i j
            * ∫ ω, (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| := abs_add_le _ _
      _ ≤ 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
            + 2 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) :=
          add_le_add (hrij i j) (hEij i j)
      _ = 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by ring
  have hfin : |((n : ℝ) * (m : ℝ))⁻¹ * ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
        ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
      ≤ 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
        + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
          + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))
        + 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by
    rw [hSE_int, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hbound : |∑ i, ∑ j, ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ ((n : ℝ) * (m : ℝ)) * (1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
            + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
              + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))))
          + ((n : ℝ) * (m : ℝ)) * (4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))) := by
      rw [hsum_split]
      refine (abs_add_le _ _).trans ?_
      exact add_le_add hC1 (hC2.trans (le_of_eq (hsum2_const _)))
    calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i, ∑ j, ∫ ω, ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
              + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
                + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))))
            + ((n : ℝ) * (m : ℝ)) * (4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)))) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.mpr hNpos))
      _ = 1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
            + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
              + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))
            + 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by
          have hN : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hNpos
          calc ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
                + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
                  + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))))
              + ((n : ℝ) * (m : ℝ)) * (4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))))
              = ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * ((1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
                + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
                  + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))))
                + 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)))) := by ring
            _ = (1 / 16 * ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ
                  + (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
                    + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))))
                + 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by
                rw [inv_mul_cancel_left₀ hN]
  have hN2 : (2 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by exact_mod_cast hnm
  have hN1 : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log ((n : ℝ) * (m : ℝ)) := Real.log_le_log (by norm_num) hN2
  have hlogNpos : 0 < Real.log ((n : ℝ) * (m : ℝ)) := lt_of_lt_of_le hlog2 hlogN
  have hBnn : (0 : ℝ) ≤ b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
    nlinarith [sq_nonneg b1, sq_nonneg b3, sq_nonneg (Real.log ((n : ℝ) * (m : ℝ))),
      mul_nonneg hb3 (sq_nonneg (Real.log ((n : ℝ) * (m : ℝ))))]
  have hBsq : (1 : ℝ) ≤ (1 / Real.log 2) ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
    have h2 : (Real.log 2) ^ 2 ≤ (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 :=
      by nlinarith [hlogN, hlog2]
    have h3 : (0 : ℝ) < (Real.log 2) ^ 2 := by positivity
    have h4 : (1 : ℝ) ≤ (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 / (Real.log 2) ^ 2 := by
      rw [le_div_iff₀ h3, one_mul]
      exact h2
    calc (1 : ℝ) ≤ (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 / (Real.log 2) ^ 2 := h4
      _ = (1 / Real.log 2) ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by ring
  have hSnn : (0 : ℝ) ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := by
    rw [one_div]
    have h := inv_pos.mpr hNpos
    linarith
  have hexp_le : b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)
      ≤ b3 * ((n : ℝ) * (m : ℝ))⁻¹ := by
    rcases lt_or_eq_of_le hb3 with hb3pos | hb3zero
    · have hexp_eq : -(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3
          = -(2 * Real.log ((n : ℝ) * (m : ℝ))) := by
        have h1 : 2 * b3 * Real.log ((n : ℝ) * (m : ℝ))
            = (2 * Real.log ((n : ℝ) * (m : ℝ))) * b3 := by ring
        rw [h1, neg_div, mul_div_cancel_right₀ _ (ne_of_gt hb3pos)]
      have hlogexp : Real.exp (Real.log ((n : ℝ) * (m : ℝ))) = (n : ℝ) * (m : ℝ) :=
        Real.exp_log (by positivity)
      have hexp2 : Real.exp (2 * Real.log ((n : ℝ) * (m : ℝ))) = ((n : ℝ) * (m : ℝ)) ^ 2 := by
        rw [show (2 : ℝ) * Real.log ((n : ℝ) * (m : ℝ))
              = Real.log ((n : ℝ) * (m : ℝ)) + Real.log ((n : ℝ) * (m : ℝ)) from by ring,
          Real.exp_add, hlogexp]
        ring
      have hexp : Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)
          = (((n : ℝ) * (m : ℝ)) ^ 2)⁻¹ := by
        rw [hexp_eq, Real.exp_neg, hexp2]
      rw [hexp]
      have hinv : (((n : ℝ) * (m : ℝ)) ^ 2)⁻¹ ≤ ((n : ℝ) * (m : ℝ))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hNpos]
        nlinarith [hN1]
      nlinarith [hinv, hb3pos]
    · subst hb3zero
      simp
  have hA1 : c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
      ≤ 4 * max c8 0 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
        * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
    have hsq : (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2
        = 4 * (b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by ring
    have hX : b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2
        ≤ 4 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      rw [hsq]
      nlinarith only [sq_nonneg b1]
    have hXnn : (0 : ℝ) ≤ b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
      nlinarith only [sq_nonneg b1, sq_nonneg (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))]
    have hmax : (0 : ℝ) ≤ max c8 0 := le_max_right c8 0
    have hB4 : (0 : ℝ) ≤ 4 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      linarith [hBnn]
    have h1 : c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
        ≤ max c8 0 * (4 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
      mul_le_mul (le_max_left c8 0) hX hXnn hmax
    have hRle : rstar ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := by
      rw [one_div]
      have h := inv_pos.mpr hNpos
      linarith
    have h2 := mul_le_mul h1 hRle (le_of_lt hrstar) (mul_nonneg hmax hB4)
    calc c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
        ≤ max c8 0 * (4 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
            * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := h2
      _ = 4 * max c8 0 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
            * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by ring
  have hA2 : c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))
      ≤ max c9 0 * (1 + (1 / Real.log 2) ^ 2)
        * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
        * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
    have hAM : b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ)))
        ≤ b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
      nlinarith only [sq_nonneg (b1 - b3 * Real.log ((n : ℝ) * (m : ℝ)))]
    have hL2 : b3 ^ 2
        ≤ (1 / Real.log 2) ^ 2 * b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hBsq (sq_nonneg b3)
      nlinarith only [h]
    have hnum : b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2
        ≤ (1 + (1 / Real.log 2) ^ 2)
          * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      nlinarith only [hAM, hL2, sq_nonneg (1 / Real.log 2), sq_nonneg b1, sq_nonneg b3,
        sq_nonneg (Real.log ((n : ℝ) * (m : ℝ)))]
    have hnum_nn : (0 : ℝ) ≤ b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2 := by
      have h1 : (0 : ℝ) ≤ b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) :=
        mul_nonneg (le_of_lt hb1) hβ
      nlinarith only [h1, sq_nonneg b3]
    have hK : (0 : ℝ) ≤ (1 + (1 / Real.log 2) ^ 2)
        * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      have h : (0 : ℝ) ≤ 1 + (1 / Real.log 2) ^ 2 := by positivity
      exact mul_nonneg h hBnn
    have hstep : c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2)
        ≤ max c9 0 * ((1 + (1 / Real.log 2) ^ 2)
          * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
      mul_le_mul (le_max_left c9 0) hnum hnum_nn (le_max_right c9 0)
    have hKnn : (0 : ℝ) ≤ max c9 0 * ((1 + (1 / Real.log 2) ^ 2)
        * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
      mul_nonneg (le_max_right c9 0) hK
    have h1N : ((n : ℝ) * (m : ℝ))⁻¹ ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := by
      rw [one_div]
      linarith [hrstar]
    calc c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ))
        = c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) * ((n : ℝ) * (m : ℝ))⁻¹ := by ring
      _ ≤ (max c9 0 * ((1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))) * ((n : ℝ) * (m : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (max c9 0 * ((1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)))
          * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := mul_le_mul_of_nonneg_left h1N hKnn
      _ = max c9 0 * (1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
            * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by ring
  have hA3 : 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
      ≤ 4 * (1 + (1 / Real.log 2) ^ 2)
        * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
        * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
    have h1 : 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
        = 8 * b1 * (b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3)) := by ring
    rw [h1]
    have hAM2 : 8 * b1 * b3 ≤ 4 * (b1 ^ 2 + b3 ^ 2) := by
      nlinarith only [sq_nonneg (b1 - b3), sq_nonneg (b1 + b3)]
    have hB2 : b1 ^ 2 + b3 ^ 2
        ≤ (1 + (1 / Real.log 2) ^ 2)
          * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      have hb3sq : b3 ^ 2
          ≤ (1 / Real.log 2) ^ 2 * b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hBsq (sq_nonneg b3)
        nlinarith only [h]
      nlinarith only [hb3sq, sq_nonneg (1 / Real.log 2), sq_nonneg b1, sq_nonneg b3,
        sq_nonneg (Real.log ((n : ℝ) * (m : ℝ)))]
    have h1N : ((n : ℝ) * (m : ℝ))⁻¹ ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := by
      rw [one_div]
      linarith [hrstar]
    have hKnn : (0 : ℝ) ≤ 4 * (1 + (1 / Real.log 2) ^ 2)
        * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      have h : (0 : ℝ) ≤ 1 + (1 / Real.log 2) ^ 2 := by positivity
      nlinarith [hBnn, h]
    calc 8 * b1 * (b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
        = 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹) +
            (8 * b1 * (b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
              - 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹)) := by ring
      _ = 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹)
            + (8 * b1 * (b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
              - 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹)) := by ring
      _ ≤ 4 * (1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
            * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
          have h2 : 8 * b1 * (b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
              - 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹) ≤ 0 := by
            have h := mul_le_mul_of_nonneg_left hexp_le (by linarith : (0 : ℝ) ≤ 8 * b1)
            linarith [h]
          have h3 : 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹)
              ≤ 4 * (1 + (1 / Real.log 2) ^ 2)
                * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
                * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
            have hstep1 : 8 * b1 * (b3 * ((n : ℝ) * (m : ℝ))⁻¹)
                = (8 * b1 * b3) * ((n : ℝ) * (m : ℝ))⁻¹ := by ring
            rw [hstep1]
            calc (8 * b1 * b3) * ((n : ℝ) * (m : ℝ))⁻¹
                ≤ (4 * (b1 ^ 2 + b3 ^ 2)) * ((n : ℝ) * (m : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_right hAM2 (by positivity)
              _ ≤ (4 * ((1 + (1 / Real.log 2) ^ 2)
                    * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)))
                    * ((n : ℝ) * (m : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_right (by linarith only [hB2] : 4 * (b1 ^ 2 + b3 ^ 2)
                    ≤ 4 * ((1 + (1 / Real.log 2) ^ 2)
                      * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))) (by positivity)
              _ ≤ (4 * ((1 + (1 / Real.log 2) ^ 2)
                    * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)))
                    * (rstar + 1 / ((n : ℝ) * (m : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1N (by
                    have hc : (0 : ℝ) ≤ 1 + (1 / Real.log 2) ^ 2 := by positivity
                    exact mul_nonneg (by norm_num)
                      (mul_nonneg hc hBnn) : (0 : ℝ) ≤ 4 *
                    ((1 + (1 / Real.log 2) ^ 2)
                      * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)))
              _ = 4 * (1 + (1 / Real.log 2) ^ 2)
                    * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
                    * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by ring
          linarith only [h2, h3]
  have hXgen : ∀ Bs S : ℝ,
      4 * max c8 0 * Bs * S + (max c9 0 * (1 + (1 / Real.log 2) ^ 2) * Bs * S
        + 4 * (1 + (1 / Real.log 2) ^ 2) * Bs * S)
      = (4 * max c8 0 + (max c9 0 + 4) * (1 + (1 / Real.log 2) ^ 2)) * S * Bs := by
    intro Bs S
    ring
  have h1 : (c8 * (b1 ^ 2 + (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) ^ 2) * rstar
        + c9 * (b1 * (2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) + b3 ^ 2) / ((n : ℝ) * (m : ℝ)))
        + 4 * b1 * (2 * b3 * Real.exp (-(2 * b3 * Real.log ((n : ℝ) * (m : ℝ))) / b3))
      ≤ 4 * max c8 0 * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
          * (rstar + 1 / ((n : ℝ) * (m : ℝ)))
        + (max c9 0 * (1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
            * (rstar + 1 / ((n : ℝ) * (m : ℝ)))
          + 4 * (1 + (1 / Real.log 2) ^ 2)
            * (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
            * (rstar + 1 / ((n : ℝ) * (m : ℝ)))) := by
    refine le_trans (add_le_add (add_le_add hA1 hA2) hA3) (le_of_eq ?_)
    rw [add_assoc]
  have hcoef' := hXgen (rstar + 1 / ((n : ℝ) * (m : ℝ)))
    (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
  linarith only [hfin, hA1, hA2, hA3, h1, hcoef']
  /- @proof-region region.target-node.session.3dc6456fd713afc2 end -/

end

end Statlib.Imported

