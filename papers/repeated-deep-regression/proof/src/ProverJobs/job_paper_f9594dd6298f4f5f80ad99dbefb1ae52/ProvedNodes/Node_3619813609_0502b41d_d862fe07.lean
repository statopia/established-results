import Statlib.Nonparametric.Approximation.Metric
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1755520958_44b5abda_49e0c252
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3077031921_baac2304_8487507e
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_979885596_59f2b758_2b3a0484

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
theorem statopia_math_node_3619813609_0502b41d : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {𝒳 : Type*} [MeasurableSpace 𝒳] (Px : Measure 𝒳)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
    (b1 beta r : ℝ) (hb1 : 0 < b1) (hbeta : 0 ≤ beta) (hr : 0 < r)
    (hf0_meas : Measurable f0) (hF_meas : IsMeasurableClass 𝓕)
    (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (hF_bound : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp)
    (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳)
    (a : Ωp → Fin n → Fin m → ℝ)
    (σ : Ωp → Fin n → Fin m → ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (ha_meas : ∀ i j, Measurable (fun ω => a ω i j))
    (ha_int : ∀ i j, Integrable (fun ω => a ω i j) μ)
    (ha_mean : ∀ i j, ∫ ω, a ω i j ∂μ = 0)
    (ha_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => a ω p.1 p.2) μ)
    (ha_bound : ∀ i j, ∀ᵐ ω ∂μ, |a ω i j| ≤ 2 * beta)
    (haX_ind : Indep (noiseBlock a) (designBlock X) μ)
    (hsig_meas : ∀ i j, Measurable (fun ω => σ ω i j))
    (hsig_rad : ∀ i j ω, σ ω i j = 1 ∨ σ ω i j = -1)
    (hsig_aX_ind : Indep (noiseBlock σ)
      (MeasurableSpace.comap
        (fun ω => fun p : Fin n × Fin m => (a ω p.1 p.2, X ω p.1 p.2))
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ × 𝒳))) μ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ
      ≤ 2 * ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ := by
  /- @proof-region region.target-node.session.88beaedfcc2c63f8 begin -/
  intro n m hn hm 𝒳 inst𝒳 Px 𝓕 f0 b1 beta r hb1 hbeta hr hf0_meas h𝓕_meas hf0_bound h𝓕_bound
    Ωp instΩp μ hμ X a σ hX_meas hX_ind hX_law ha_meas ha_int ha_mean ha_ind ha_bound haX_ind
    hσ_meas hσ_rad hσ_aX_ind G hG
  have hISE_nonneg : ∀ f : 𝒳 → ℝ, 0 ≤ integratedSquaredError Px f f0 := fun f =>
    Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
  have hD : ∀ f ∈ G, 0 < integratedSquaredError Px f f0 + r := by
    intro f _
    have := hISE_nonneg f
    linarith
  have hpt : ∀ f ∈ G, ∀ x : 𝒳, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 := h𝓕_bound f (hG f hf) x
    have h2 := hf0_bound x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hratio : ∀ f ∈ G, ∀ x : 𝒳,
      |(f x - f0 x) / (integratedSquaredError Px f f0 + r)| ≤ 2 * b1 / r := by
    intro f hf x
    have hDf := hD f hf
    rw [abs_div, abs_of_pos hDf, div_eq_mul_inv, div_eq_mul_inv]
    have hDinv : (integratedSquaredError Px f f0 + r)⁻¹ ≤ r⁻¹ := by
      have hI := hISE_nonneg f
      gcongr
      linarith
    have hb : (0:ℝ) ≤ 2 * b1 := by linarith
    calc |f x - f0 x| * (integratedSquaredError Px f f0 + r)⁻¹
        ≤ (2 * b1) * (integratedSquaredError Px f f0 + r)⁻¹ :=
          mul_le_mul_of_nonneg_right (hpt f hf x) (inv_nonneg.2 hDf.le)
      _ ≤ (2 * b1) * r⁻¹ := mul_le_mul_of_nonneg_left hDinv hb
  have hσ_abs : ∀ (p : Fin n × Fin m) (ω : Ωp), |σ ω p.1 p.2| = 1 := by
    intro p ω
    rcases hσ_rad p.1 p.2 ω with h | h <;> rw [h] <;> norm_num
  have hterm_abs : ∀ (ω : Ωp) (f : 𝒳 → ℝ) (p : Fin n × Fin m),
      |σ ω p.1 p.2 * a ω p.1 p.2 * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r))|
        = |a ω p.1 p.2 * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r))| := by
    intro ω f p
    simp only [abs_mul, hσ_abs p ω, one_mul]
  have hae : ∀ᵐ ω ∂μ, ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta := by
    rw [MeasureTheory.ae_all_iff]
    exact fun p => ha_bound p.1 p.2
  have hNpos : (0:ℝ) < (n:ℝ) * (m:ℝ) := by
    have h1 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have h2 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
    positivity
  have hsup_bridge : ∀ (hne : G.Nonempty) (x : (𝒳 → ℝ) → ℝ),
      (∀ f ∈ G, 0 ≤ x f) → (⨆ f ∈ G, x f) = G.sup' hne x := by
    intro hne x hx
    have h0 : (0:ℝ) ≤ G.sup' hne x := by
      obtain ⟨f0, hf0⟩ := hne
      exact le_trans (hx f0 hf0) (Finset.le_sup' x hf0)
    refine le_antisymm ?_ ?_
    · refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) h0) h0
      exact Finset.le_sup' x hf
    · refine (Finset.sup'_le_iff hne x).2 (fun f hf => ?_)
      have hb1 : BddAbove (Set.range (fun _ : f ∈ G => x f)) :=
        ⟨_, by rintro y ⟨i, rfl⟩; exact le_rfl⟩
      have hb2 : BddAbove (Set.range (fun g : 𝒳 → ℝ => ⨆ (_ : g ∈ G), x g)) :=
        ⟨∑ g ∈ G, x g, by
          rintro y ⟨g, rfl⟩
          refine Real.iSup_le (fun hg => ?_) (Finset.sum_nonneg (fun g hg => hx g hg))
          exact Finset.single_le_sum (fun g hg => hx g hg) hg⟩
      exact le_trans (le_ciSup hb1 hf) (le_ciSup hb2 f)
  have hsup_empty : ∀ (x : (𝒳 → ℝ) → ℝ), G = ∅ → (⨆ f ∈ G, x f) = 0 := by
    intro x hG0
    rw [hG0]
    refine le_antisymm ?_ ?_
    · refine Real.iSup_le (fun f => Real.iSup_le (fun hf => absurd hf (by simp)) le_rfl) le_rfl
    · exact Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => absurd hf (by simp)))
  have hNm : ((n:ℝ) * (m:ℝ)) * ((n:ℝ) * (m:ℝ))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hNpos)
  have hAF_bound : ∀ᵐ ω ∂μ, ∀ f ∈ G,
      |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| ≤ 4 * beta * b1 / r := by
    filter_upwards [hae] with ω hω
    intro f hf
    have hM : (0:ℝ) ≤ 2 * beta * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by positivity
    have hterm : ∀ i : Fin n, ∀ j : Fin m,
        |a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|
          ≤ 2 * beta * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
      intro i j
      have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
      have h2 : |((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r))| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r) := by
        rw [abs_mul, abs_of_pos hNinv]
        exact mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le
      rw [abs_mul]
      exact mul_le_mul (hω ⟨i, j⟩) h2 (abs_nonneg _) (by linarith)
    calc |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|
        ≤ ∑ i : Fin n, |∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
          |a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
          (2 * beta * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = 4 * beta * b1 / r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNne : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hNpos
          field_simp
          ring
  have hDF_bound : ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂μ, ∀ f ∈ G,
      |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| ≤ 8 * beta * b1 / r := by
    filter_upwards [hae] with ω hω
    filter_upwards [hae] with ω' hω'
    intro f hf
    have hterm : ∀ i : Fin n, ∀ j : Fin m,
        |(a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|
          ≤ (4 * beta) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
      intro i j
      have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
      have hc : |((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r))| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r) := by
        rw [abs_mul, abs_of_pos hNinv]
        exact mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le
      have h4 : |a ω i j - a ω' i j| ≤ 4 * beta := by
        calc |a ω i j - a ω' i j| ≤ |a ω i j| + |a ω' i j| := abs_sub _ _
          _ ≤ 2 * beta + 2 * beta := add_le_add (hω ⟨i, j⟩) (hω' ⟨i, j⟩)
          _ = 4 * beta := by ring
      rw [abs_mul]
      exact mul_le_mul h4 hc (abs_nonneg _) (by linarith)
    calc |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|
        ≤ ∑ i : Fin n, |∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
          |(a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
          ((4 * beta) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = 8 * beta * b1 / r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNne : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hNpos
          field_simp
          ring
  have hmeas_mem : ∀ f ∈ 𝓕, Measurable f := fun f hf => h𝓕_meas f hf
  have hu_meas : ∀ f ∈ G, ∀ p : Fin n × Fin m,
      Measurable (fun ω : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
        ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r))) := by
    intro f hf p
    have h1 : Measurable (fun ω : Ωp => f (X ω p.1 p.2)) :=
      (hmeas_mem f (hG f hf)).comp (hX_meas p.1 p.2)
    have h2 : Measurable (fun ω : Ωp => f0 (X ω p.1 p.2)) :=
      hf0_meas.comp (hX_meas p.1 p.2)
    exact ((h1.sub h2).div_const _).const_mul _
  have hmeas_A : Measurable (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) := by
    rcases G.eq_empty_or_nonempty with h0 | hne
    · have hz : (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) = fun _ => (0:ℝ) := by
        funext ω
        exact hsup_empty _ h0
      rw [hz]
      exact measurable_const
    · have hfun : (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)
          = (fun ω : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω
        exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
      rw [hfun]
      have h2 : Measurable (G.sup' hne (fun f => fun ω : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) :=
        Finset.measurable_sup' hne (fun f hf =>
          continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ (fun i _ =>
              Finset.measurable_sum Finset.univ (fun j _ =>
                (ha_meas i j).mul (hu_meas f hf ⟨i, j⟩)))))
      have hEq : (fun ω : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|))
          = (G.sup' hne (fun f => fun ω : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω
        rw [Finset.sup'_apply]
      rw [hEq]
      exact h2
  have hmeas_B : Measurable (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) := by
    rcases G.eq_empty_or_nonempty with h0 | hne
    · have hz : (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) = fun _ => (0:ℝ) := by
        funext ω
        exact hsup_empty _ h0
      rw [hz]
      exact measurable_const
    · have hfun : (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)
          = (fun ω : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω
        exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
      rw [hfun]
      have h2 : Measurable (G.sup' hne (fun f => fun ω : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) :=
        Finset.measurable_sup' hne (fun f hf =>
          continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ (fun i _ =>
              Finset.measurable_sum Finset.univ (fun j _ =>
                ((hσ_meas i j).mul (ha_meas i j)).mul (hu_meas f hf ⟨i, j⟩)))))
      have hEq : (fun ω : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|))
          = (G.sup' hne (fun f => fun ω : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω
        rw [Finset.sup'_apply]
      rw [hEq]
      exact h2
  have hAF_int : ∀ f ∈ G, Integrable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
      a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))) μ := by
    intro f hf
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => ?_)
    have hbnd : ∀ ω : Ωp, |((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r))| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r) := by
      intro ω
      have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
      rw [abs_mul, abs_of_pos hNinv]
      exact mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le
    refine Integrable.mono'
      ((ha_int i j).abs.mul_const (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)))
      ((ha_meas i j).mul (hu_meas f hf ⟨i, j⟩)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbnd ω) (abs_nonneg _)
  have hBF_int : ∀ f ∈ G, Integrable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
      σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))) μ := by
    intro f hf
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => ?_)
    have hbnd : ∀ ω : Ωp, |((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r))| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r) := by
      intro ω
      have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
      rw [abs_mul, abs_of_pos hNinv]
      exact mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le
    refine Integrable.mono'
      ((ha_int i j).abs.mul_const (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)))
      (((hσ_meas i j).mul (ha_meas i j)).mul (hu_meas f hf ⟨i, j⟩)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hσ_abs ⟨i, j⟩ ω, one_mul]
    exact mul_le_mul_of_nonneg_left (hbnd ω) (abs_nonneg _)
  have hdomA : Integrable (fun ω : Ωp => ∑ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) μ :=
    MeasureTheory.integrable_finset_sum G (fun f hf => (hAF_int f hf).abs)
  have hInt_A : Integrable (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) μ := by
    refine Integrable.mono' hdomA hmeas_A.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))]
    refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_)
      (Finset.sum_nonneg (fun g hg => abs_nonneg _)))
      (Finset.sum_nonneg (fun g hg => abs_nonneg _))
    have key : |∑ i : Fin n, ∑ j : Fin m,
        a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|
        ≤ ∑ g ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px g f0 + r)))| :=
      Finset.single_le_sum (f := fun g : 𝒳 → ℝ => |∑ i : Fin n, ∑ j : Fin m,
        a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px g f0 + r)))|) (fun g hg => abs_nonneg _) hf
    exact key
  have hdomB : Integrable (fun ω : Ωp => ∑ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) μ :=
    MeasureTheory.integrable_finset_sum G (fun f hf => (hBF_int f hf).abs)
  have hInt_B : Integrable (fun ω : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) μ := by
    refine Integrable.mono' hdomB hmeas_B.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))]
    refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_)
      (Finset.sum_nonneg (fun g hg => abs_nonneg _)))
      (Finset.sum_nonneg (fun g hg => abs_nonneg _))
    have key : |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|
        ≤ ∑ g ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px g f0 + r)))| :=
      Finset.single_le_sum (f := fun g : 𝒳 → ℝ => |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px g f0 + r)))|) (fun g hg => abs_nonneg _) hf
    exact key
  have hmeas_pair : Measurable (fun z : Ωp × Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
        (integratedSquaredError Px f f0 + r)))|) := by
    rcases G.eq_empty_or_nonempty with h0 | hne
    · have hz : (fun z : Ωp × Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|) = fun _ => (0:ℝ) := by
        funext z
        exact hsup_empty _ h0
      rw [hz]
      exact measurable_const
    · have hfun : (fun z : Ωp × Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|)
          = (fun z : Ωp × Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext z
        exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
      rw [hfun]
      have h2 : Measurable (G.sup' hne (fun f => fun z : Ωp × Ωp => |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|)) :=
        Finset.measurable_sup' hne (fun f hf =>
          continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ (fun i _ =>
              Finset.measurable_sum Finset.univ (fun j _ =>
                (((ha_meas i j).comp measurable_fst).sub ((ha_meas i j).comp measurable_snd)).mul
                  ((hu_meas f hf ⟨i, j⟩).comp measurable_fst)))))
      have hEq : (fun z : Ωp × Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|))
          = (G.sup' hne (fun f => fun z : Ωp × Ωp => |∑ i : Fin n, ∑ j : Fin m,
          (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X z.1 i j) - f0 (X z.1 i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext z
        rw [Finset.sup'_apply]
      rw [hEq]
      exact h2
  have hInt_Bouter : Integrable (fun ω : Ωp => ∫ ω', ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))| ∂μ) μ := by
    have hC : (0:ℝ) ≤ 8 * beta * b1 / r := by positivity
    refine Integrable.mono' (integrable_const (8 * beta * b1 / r))
      (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
        hmeas_pair.aestronglyMeasurable) ?_
    filter_upwards [hDF_bound] with ω hω
    have hb : ∀ᵐ ω' ∂μ, ‖⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|‖ ≤ 8 * beta * b1 / r := by
      filter_upwards [hω] with ω' hω'
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))]
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => hω' f hf) hC) hC
    calc ‖∫ ω', ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))| ∂μ‖
        ≤ (8 * beta * b1 / r) * (μ Set.univ).toReal :=
          MeasureTheory.norm_integral_le_of_norm_le_const hb
      _ = 8 * beta * b1 / r := by
          rw [hμ.measure_univ, ENNReal.toReal_one, mul_one]
  have hDF_int_pt : ∀ (ω : Ωp) (f : 𝒳 → ℝ), Integrable (fun ω' : Ωp => ∑ i : Fin n, ∑ j : Fin m,
      (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))) μ := by
    intro ω f
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => ?_)
    have h : Integrable (fun ω' : Ωp =>
        a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))
        - a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))) μ :=
      (integrable_const _).sub ((ha_int i j).mul_const _)
    simpa only [sub_mul] using h
  have hmeas_sec : ∀ (ω : Ωp), Measurable (fun ω' : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) := by
    intro ω
    rcases G.eq_empty_or_nonempty with h0 | hne
    · have hz : (fun ω' : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) = fun _ => (0:ℝ) := by
        funext ω'
        exact hsup_empty _ h0
      rw [hz]
      exact measurable_const
    · have hfun : (fun ω' : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)
          = (fun ω' : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω'
        exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
      rw [hfun]
      have h2 : Measurable (G.sup' hne (fun f => fun ω' : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) :=
        Finset.measurable_sup' hne (fun f hf =>
          continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ (fun i _ =>
              Finset.measurable_sum Finset.univ (fun j _ =>
                ((measurable_const (a := a ω i j)).sub (ha_meas i j)).mul_const _))))
      have hEq : (fun ω' : Ωp => G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|))
          = (G.sup' hne (fun f => fun ω' : Ωp => |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)) := by
        funext ω'
        rw [Finset.sup'_apply]
      rw [hEq]
      exact h2
  have hDF_sup_int : ∀ᵐ ω ∂μ, Integrable (fun ω' : Ωp => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
      (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)))|) μ := by
    have hC : (0:ℝ) ≤ 8 * beta * b1 / r := by positivity
    filter_upwards [hDF_bound] with ω hω
    refine Integrable.mono' (integrable_const (8 * beta * b1 / r))
      (hmeas_sec ω).aestronglyMeasurable ?_
    filter_upwards [hω] with ω' hω'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))]
    exact Real.iSup_le (fun f => Real.iSup_le (fun hf => hω' f hf) hC) hC
  have hstep : ∀ᵐ ω ∂μ, ∀ f : ↥G,
      |∑ p : Fin n × Fin m,
          a ω p.1 p.2 * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f.1 f0 + r)))|
        ≤ ∫ ω', |∑ p : Fin n × Fin m,
            (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f.1 f0 + r)))| ∂μ := by
    rw [MeasureTheory.ae_all_iff]
    intro f
    exact statopia_math_node_1755520958_44b5abda μ
      (fun ω (p : Fin n × Fin m) => a ω p.1 p.2)
      (fun ω (p : Fin n × Fin m) => ((n : ℝ) * (m : ℝ))⁻¹ *
        ((f.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f.1 f0 + r)))
      (fun p => ha_meas p.1 p.2) (fun p => hu_meas f.1 f.2 p)
      (fun p => ha_int p.1 p.2) (fun p => ha_mean p.1 p.2)
  have hstep2 : ∀ᵐ ω ∂μ,
      (⨆ f ∈ G, |∑ p : Fin n × Fin m,
          a ω p.1 p.2 * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r)))|)
        ≤ (⨆ f ∈ G, ∫ ω', |∑ p : Fin n × Fin m,
            (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r)))| ∂μ) := by
    filter_upwards [hstep] with ω hω
    have hY : ∀ g : 𝒳 → ℝ, (0:ℝ) ≤ ∫ ω', |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px g f0 + r)))| ∂μ :=
      fun g => integral_nonneg (fun x => abs_nonneg _)
    have hRHS : (0:ℝ) ≤ (⨆ f ∈ G, ∫ ω', |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))| ∂μ) :=
      Real.iSup_nonneg (fun g => Real.iSup_nonneg (fun _ => hY g))
    have hBdd : BddAbove (Set.range (fun g : 𝒳 → ℝ => ⨆ (_ : g ∈ G), ∫ ω', |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px g f0 + r)))| ∂μ)) := by
      refine ⟨∑ g ∈ G, ∫ ω', |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px g f0 + r)))| ∂μ, ?_⟩
      rintro x ⟨g, rfl⟩
      refine Real.iSup_le (fun hg => ?_) (Finset.sum_nonneg (fun g _ => hY g))
      exact Finset.single_le_sum (fun g _ => hY g) hg
    refine Real.iSup_le (fun f => ?_) hRHS
    refine Real.iSup_le (fun hf => ?_) hRHS
    refine le_trans (hω ⟨f, hf⟩) (le_trans ?_ (le_ciSup hBdd f))
    have hb2 : BddAbove (Set.range (fun _ : f ∈ G => ∫ ω', |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))| ∂μ)) :=
      ⟨_, by rintro y ⟨i, rfl⟩; exact le_rfl⟩
    exact le_ciSup hb2 hf
  have hstep3 : ∀ᵐ ω ∂μ,
      (⨆ f ∈ G, |∑ p : Fin n × Fin m, a ω p.1 p.2 * (((n : ℝ) * (m : ℝ))⁻¹ *
        ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) / (integratedSquaredError Px f f0 + r)))|)
        ≤ ∫ ω', (⨆ f ∈ G, |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
          (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ := by
    filter_upwards [hstep2, hDF_sup_int] with ω hω hInt
    have hRHS : (0:ℝ) ≤ ∫ ω', (⨆ f ∈ G, |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
        (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|) ∂μ :=
      integral_nonneg (fun x => Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))
    refine le_trans hω (Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) hRHS) hRHS)
    have ht : Integrable (fun ω' : Ωp => |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
        (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|) μ := by
      simpa only [Fintype.sum_prod_type] using (hDF_int_pt ω f).abs
    have hpt : ∀ ω' : Ωp, |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
        (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|
        ≤ (⨆ g ∈ G, |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
          (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px g f0 + r)))|) := by
      intro ω'
      have hb1 : BddAbove (Set.range (fun _ : f ∈ G => |∑ p : Fin n × Fin m,
          (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r)))|)) :=
        ⟨_, by rintro y ⟨i, rfl⟩; exact le_rfl⟩
      have hb2 : BddAbove (Set.range (fun g : 𝒳 → ℝ => ⨆ (_ : g ∈ G), |∑ p : Fin n × Fin m,
          (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px g f0 + r)))|)) :=
        ⟨∑ g ∈ G, |∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px g f0 + r)))|, by
          rintro y ⟨g, rfl⟩
          refine Real.iSup_le (fun hg => ?_) (Finset.sum_nonneg (fun g hg => abs_nonneg _))
          exact Finset.single_le_sum (f := fun g : 𝒳 → ℝ => |∑ p : Fin n × Fin m,
            (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((g (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px g f0 + r)))|) (fun g hg => abs_nonneg _) hg⟩
      exact le_trans (le_ciSup hb1 hf) (le_ciSup hb2 f)
    have ht2 : Integrable (fun ω' : Ωp => (⨆ f ∈ G, |∑ p : Fin n × Fin m,
        (a ω p.1 p.2 - a ω' p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))|)) μ := by
      simpa only [Fintype.sum_prod_type] using hInt
    exact integral_mono ht ht2 hpt
  have h2_tri : ∀ (ω ω' : Ωp),
      (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|)
        ≤ (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|)
        + (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|) := by
    intro ω ω'
    have h1nn : (0:ℝ) ≤ (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|) :=
      Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
    have h2nn : (0:ℝ) ≤ (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|) :=
      Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
    have hR : (0:ℝ) ≤ (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|)
        + (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|) := by
      linarith
    refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) hR) hR
    have hb1 : BddAbove (Set.range (fun _ : f ∈ G =>
        |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|)) :=
      ⟨_, by rintro y ⟨i, rfl⟩; exact le_rfl⟩
    have hb2 : BddAbove (Set.range (fun g : 𝒳 → ℝ => ⨆ (_ : g ∈ G),
        |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|)) :=
      ⟨∑ g ∈ G, |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|, by
        rintro y ⟨g, rfl⟩
        refine Real.iSup_le (fun hg => ?_) (Finset.sum_nonneg (fun g hg => abs_nonneg _))
        exact Finset.single_le_sum (f := fun g : 𝒳 → ℝ =>
          |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|)
          (fun g hg => abs_nonneg _) hg⟩
    have hb3 : BddAbove (Set.range (fun _ : f ∈ G =>
        |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|)) :=
      ⟨_, by rintro y ⟨i, rfl⟩; exact le_rfl⟩
    have hb4 : BddAbove (Set.range (fun g : 𝒳 → ℝ => ⨆ (_ : g ∈ G),
        |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|)) :=
      ⟨∑ g ∈ G, |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|, by
        rintro y ⟨g, rfl⟩
        refine Real.iSup_le (fun hg => ?_) (Finset.sum_nonneg (fun g hg => abs_nonneg _))
        exact Finset.single_le_sum (f := fun g : 𝒳 → ℝ =>
          |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((g (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px g f0 + r)))|)
          (fun g hg => abs_nonneg _) hg⟩
    have hid : (∑ i : Fin n, ∑ j : Fin m, σ ω i j * (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))))
        = (∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))))
          - (∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have hstep1 : |∑ i : Fin n, ∑ j : Fin m, σ ω i j * (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|
        ≤ |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))|
          + |∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω' i j * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))| := by
      rw [hid]
      exact abs_sub _ _
    exact le_trans hstep1 (add_le_add (le_trans (le_ciSup hb1 hf) (le_ciSup hb2 f))
      (le_trans (le_ciSup hb3 hf) (le_ciSup hb4 f)))
  have hsum1 : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)
        = ∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r))) := by
    intro ω f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_div_assoc]
    ring
  have hsum2 : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)
        = ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r))) := by
    intro ω f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_div_assoc]
    ring
  have hcore :
      (∫ ω, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ)
        ≤ 2 * ∫ ω, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ := by
    have h1 : (∫ ω, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|) ∂μ)
        ≤ ∫ ω, (∫ ω', (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ) ∂μ := by
      refine integral_mono_ae hInt_A hInt_Bouter ?_
      filter_upwards [hstep3] with ω hω
      simpa only [Fintype.sum_prod_type] using hω
    have h2 : (∫ ω, (∫ ω', (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|) ∂μ) ∂μ)
        ≤ 2 * ∫ ω, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ := by
      have hY_meas : ∀ p : Fin n × Fin m, Measurable (fun ω : Ωp => a ω p.1 p.2) :=
        fun p => ha_meas p.1 p.2
      have hXarr_meas : ∀ p : Fin n × Fin m, Measurable (fun ω : Ωp => X ω p.1 p.2) :=
        fun p => hX_meas p.1 p.2
      have hσarr_meas : Measurable (fun ω : Ωp => fun p : Fin n × Fin m => σ ω p.1 p.2) :=
        measurable_pi_iff.2 (fun p => hσ_meas p.1 p.2)
      obtain ⟨hZ_ind, hZ_symm, hZX_ind, hσ_meas_pair, hσ_rad_pair, hσ_ind_pair, hSigENN, hSigR⟩ :=
        statopia_math_node_979885596_59f2b758 μ
          (fun ω (p : Fin n × Fin m) => a ω p.1 p.2)
          (fun ω (p : Fin n × Fin m) => X ω p.1 p.2)
          (fun ω (p : Fin n × Fin m) => σ ω p.1 p.2)
          hY_meas hXarr_meas ha_ind hσarr_meas (fun ω p => hσ_rad p.1 p.2 ω)
          haX_ind hσ_aX_ind
      have hZ_meas : ∀ p : Fin n × Fin m,
          Measurable (fun z : Ωp × Ωp => a z.1 p.1 p.2 - a z.2 p.1 p.2) := by
        intro p
        exact ((ha_meas p.1 p.2).comp measurable_fst).sub ((ha_meas p.1 p.2).comp measurable_snd)
      have hZX_meas : ∀ p : Fin n × Fin m, Measurable (fun z : Ωp × Ωp => X z.1 p.1 p.2) :=
        fun p => (hX_meas p.1 p.2).comp measurable_fst
      obtain ⟨-, hSigInt⟩ := statopia_math_node_3077031921_baac2304 (μ.prod μ)
        (fun z (p : Fin n × Fin m) => a z.1 p.1 p.2 - a z.2 p.1 p.2)
        (fun z (p : Fin n × Fin m) => X z.1 p.1 p.2)
        (fun z (p : Fin n × Fin m) => σ z.1 p.1 p.2)
        hZ_meas hZX_meas hZ_ind hZ_symm hZX_ind hσ_meas_pair hσ_rad_pair hσ_ind_pair
      set Ftest : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) → ℝ :=
        fun q => ⨆ f ∈ G, |∑ p : Fin n × Fin m,
          q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (q.2 p) - f0 (q.2 p)) /
            (integratedSquaredError Px f f0 + r)))| with hFtest_def
      have hFtest_meas : Measurable Ftest := by
        rw [hFtest_def]
        rcases G.eq_empty_or_nonempty with h0 | hne
        · have hz : (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) => ⨆ f ∈ G,
              |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|) =
              fun _ => (0:ℝ) := by
            funext q
            exact hsup_empty _ h0
          rw [hz]
          exact measurable_const
        · have hfun : (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) => ⨆ f ∈ G,
              |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|)
              = fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
                  G.sup' hne (fun f => |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                    ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|) := by
            funext q
            exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
          rw [hfun]
          have hsm : Measurable (G.sup' hne (fun f =>
              fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
              |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|)) :=
            Finset.measurable_sup' hne (fun f hf =>
              continuous_abs.measurable.comp
                (Finset.measurable_sum Finset.univ (fun p _ =>
                  ((measurable_pi_apply p).comp measurable_fst).mul
                    (((((hmeas_mem f (hG f hf)).comp ((measurable_pi_apply p).comp measurable_snd)).sub
                      (hf0_meas.comp ((measurable_pi_apply p).comp measurable_snd))).div_const _).const_mul _))))
          have hEq : (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
              G.sup' hne (fun f => |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|))
              = (G.sup' hne (fun f => fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
              |∑ p : Fin n × Fin m, q.1 p * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (q.2 p) - f0 (q.2 p)) / (integratedSquaredError Px f f0 + r)))|)) := by
            funext q
            rw [Finset.sup'_apply]
          rw [hEq]
          exact hsm
      have hkey := hSigInt Ftest hFtest_meas
        (Or.inl (fun q => Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))))
      have hG1_eq : (∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ z.1 i j * (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, Ftest ((fun p : Fin n × Fin m =>
              σ z.1 p.1 p.2 * (a z.1 p.1 p.2 - a z.2 p.1 p.2)),
            (fun p : Fin n × Fin m => X z.1 p.1 p.2)) ∂(μ.prod μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        simp only [hFtest_def, Fintype.sum_prod_type]
      have hF1_eq : (∫ z : Ωp × Ωp, Ftest ((fun p : Fin n × Fin m =>
              a z.1 p.1 p.2 - a z.2 p.1 p.2),
            (fun p : Fin n × Fin m => X z.1 p.1 p.2)) ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
            (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        simp only [hFtest_def, Fintype.sum_prod_type]
      have hG1F1 : (∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          σ z.1 i j * (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
            (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ) := by
        rw [hG1_eq, hkey, ← hF1_eq]
      set Φtest : (Fin n × Fin m → ℝ × 𝒳) → (Fin n × Fin m → ℝ) → ℝ :=
        fun q y => ⨆ f ∈ G, |∑ p : Fin n × Fin m, (q p).1 * y p *
          (((n : ℝ) * (m : ℝ))⁻¹ * ((f ((q p).2) - f0 ((q p).2)) /
            (integratedSquaredError Px f f0 + r)))| with hΦtest_def
      have hΦtest_meas : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
          Φtest p.1 p.2) := by
        rw [hΦtest_def]
        rcases G.eq_empty_or_nonempty with h0 | hne
        · have hz : (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) => ⨆ f ∈ G,
              |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f ((p.1 p').2) - f0 ((p.1 p').2)) / (integratedSquaredError Px f f0 + r)))|) =
              fun _ => (0:ℝ) := by
            funext p
            exact hsup_empty _ h0
          rw [hz]
          exact measurable_const
        · have hfun : (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) => ⨆ f ∈ G,
              |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f ((p.1 p').2) - f0 ((p.1 p').2)) / (integratedSquaredError Px f f0 + r)))|)
              = fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) => G.sup' hne (fun f =>
                  |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' * (((n : ℝ) * (m : ℝ))⁻¹ *
                    ((f ((p.1 p').2) - f0 ((p.1 p').2)) /
                      (integratedSquaredError Px f f0 + r)))|) := by
            funext p
            exact hsup_bridge hne _ (fun f _ => abs_nonneg _)
          rw [hfun]
          have hsm : Measurable (G.sup' hne (fun f =>
              fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
              |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f ((p.1 p').2) - f0 ((p.1 p').2)) /
                  (integratedSquaredError Px f f0 + r)))|)) := by
            refine Finset.measurable_sup' hne (fun f hf => ?_)
            refine continuous_abs.measurable.comp
              (Finset.measurable_sum Finset.univ (fun p' _ => ?_))
            have hq1 : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
                (p.1 p').1) := measurable_fst.comp ((measurable_pi_apply p').comp measurable_fst)
            have hq2 : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
                p.2 p') := (measurable_pi_apply p').comp measurable_snd
            have hq3 : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
                (p.1 p').2) := measurable_snd.comp ((measurable_pi_apply p').comp measurable_fst)
            have hfq : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
                f ((p.1 p').2)) := (hmeas_mem f (hG f hf)).comp hq3
            have hf0q : Measurable (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
                f0 ((p.1 p').2)) := hf0_meas.comp hq3
            exact (hq1.mul hq2).mul
              (((hfq.sub hf0q).div_const (integratedSquaredError Px f f0 + r)).const_mul
                (((n : ℝ) * (m : ℝ))⁻¹))
          have hEq : (fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
              G.sup' hne (fun f => |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' *
                (((n : ℝ) * (m : ℝ))⁻¹ * ((f ((p.1 p').2) - f0 ((p.1 p').2)) /
                  (integratedSquaredError Px f f0 + r)))|))
              = (G.sup' hne (fun f => fun p : (Fin n × Fin m → ℝ × 𝒳) × (Fin n × Fin m → ℝ) =>
              |∑ p' : Fin n × Fin m, (p.1 p').1 * p.2 p' * (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f ((p.1 p').2) - f0 ((p.1 p').2)) /
                  (integratedSquaredError Px f f0 + r)))|)) := by
            funext p
            rw [Finset.sup'_apply]
          rw [hEq]
          exact hsm
      set Pf : Ωp × Ωp → ℝ := fun z => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r)))| with hPf_def
      set Qf : Ωp × Ωp → ℝ := fun z => Ftest
        ((fun p : Fin n × Fin m => σ z.1 p.1 p.2 * (a z.1 p.1 p.2 - a z.2 p.1 p.2)),
          (fun p : Fin n × Fin m => X z.1 p.1 p.2)) with hQf_def
      set Tf : Ωp × Ωp → ℝ := fun z => Ftest
        ((fun p : Fin n × Fin m => σ z.1 p.1 p.2 * a z.2 p.1 p.2),
          (fun p : Fin n × Fin m => X z.1 p.1 p.2)) with hTf_def
      set AP : Ωp → ℝ := fun ω => ⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))| with hAP_def
      set Ddom : Ωp × Ωp → ℝ := fun z => ∑ i : Fin n, ∑ j : Fin m,
        (|a z.1 i j| + |a z.2 i j|) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) with hDdom_def
      have hmeasQf : Measurable Qf := by
        rw [hQf_def]
        refine hFtest_meas.comp (Measurable.prod ?_ ?_)
        · exact measurable_pi_iff.2 (fun p => ((hσ_meas p.1 p.2).comp measurable_fst).mul
            (((ha_meas p.1 p.2).comp measurable_fst).sub ((ha_meas p.1 p.2).comp measurable_snd)))
        · exact measurable_pi_iff.2 (fun p => (hX_meas p.1 p.2).comp measurable_fst)
      have hmeasTf : Measurable Tf := by
        rw [hTf_def]
        refine hFtest_meas.comp (Measurable.prod ?_ ?_)
        · exact measurable_pi_iff.2 (fun p => ((hσ_meas p.1 p.2).comp measurable_fst).mul
            ((ha_meas p.1 p.2).comp measurable_snd))
        · exact measurable_pi_iff.2 (fun p => (hX_meas p.1 p.2).comp measurable_fst)
      have hmeasPf : Measurable Pf := by
        rw [hPf_def]
        exact hmeas_pair
      have hAP_int : Integrable AP μ := by
        rw [hAP_def]
        exact hInt_B
      have hD1_int : Integrable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m, |a ω i j|) μ := by
        refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
        exact MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => (ha_int i j).abs)
      have hRterm : ∀ z : Ωp × Ωp, (0:ℝ) ≤ ∑ i : Fin n, ∑ j : Fin m,
          (|a z.1 i j| + |a z.2 i j|) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
        intro z
        exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
          mul_nonneg (by positivity) (by positivity)))
      have hDdom_int : Integrable Ddom (μ.prod μ) := by
        rw [hDdom_def]
        refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
        refine MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => ?_)
        exact (((ha_int i j).abs.comp_fst μ).add ((ha_int i j).abs.comp_snd μ)).mul_const _
      have habs_sum : ∀ (g : Fin n → Fin m → ℝ),
          |∑ i : Fin n, ∑ j : Fin m, g i j| ≤ ∑ i : Fin n, ∑ j : Fin m, |g i j| := by
        intro g
        refine (Finset.abs_sum_le_sum_abs (fun i : Fin n => ∑ j : Fin m, g i j) Finset.univ).trans ?_
        exact Finset.sum_le_sum (fun i _ =>
          Finset.abs_sum_le_sum_abs (fun j : Fin m => g i j) Finset.univ)
      have hbnd_term : ∀ (z : Ωp × Ωp) (f : 𝒳 → ℝ), f ∈ G → ∀ p : Fin n × Fin m,
          |(a z.1 p.1 p.2 - a z.2 p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 p.1 p.2) - f0 (X z.1 p.1 p.2)) / (integratedSquaredError Px f f0 + r)))|
            ≤ (|a z.1 p.1 p.2| + |a z.2 p.1 p.2|) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
        intro z f hf p
        have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
        rw [abs_mul, abs_mul, abs_of_pos hNinv]
        exact mul_le_mul (abs_sub _ _) (mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le)
          (mul_nonneg hNinv.le (abs_nonneg _)) (by positivity)
      have hbnd_termσ : ∀ (z : Ωp × Ωp) (f : 𝒳 → ℝ), f ∈ G → ∀ p : Fin n × Fin m,
          |σ z.1 p.1 p.2 * (a z.1 p.1 p.2 - a z.2 p.1 p.2) * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 p.1 p.2) - f0 (X z.1 p.1 p.2)) / (integratedSquaredError Px f f0 + r)))|
            ≤ (|a z.1 p.1 p.2| + |a z.2 p.1 p.2|) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
        intro z f hf p
        rw [mul_assoc, abs_mul, hσ_abs ⟨p.1, p.2⟩ z.1, one_mul]
        exact hbnd_term z f hf p
      have hbnd_termσ₂ : ∀ (z : Ωp × Ωp) (f : 𝒳 → ℝ), f ∈ G → ∀ p : Fin n × Fin m,
          |σ z.1 p.1 p.2 * a z.2 p.1 p.2 * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 p.1 p.2) - f0 (X z.1 p.1 p.2)) / (integratedSquaredError Px f f0 + r)))|
            ≤ (|a z.1 p.1 p.2| + |a z.2 p.1 p.2|) * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
        intro z f hf p
        have hNinv : (0:ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hNpos
        have hX : |a z.2 p.1 p.2 * (((n : ℝ) * (m : ℝ))⁻¹ *
            ((f (X z.1 p.1 p.2) - f0 (X z.1 p.1 p.2)) / (integratedSquaredError Px f f0 + r)))|
            ≤ |a z.2 p.1 p.2| * (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1 / r)) := by
          rw [abs_mul, abs_mul, abs_of_pos hNinv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hratio f hf _) hNinv.le) (abs_nonneg _)
        rw [mul_assoc, abs_mul, hσ_abs ⟨p.1, p.2⟩ z.1, one_mul]
        refine hX.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (a z.1 p.1 p.2)]) (by positivity)
      have hDdom_nn : ∀ z : Ωp × Ωp, 0 ≤ Ddom z := by
        intro z
        rw [hDdom_def]
        exact hRterm z
      have hPf_nn : ∀ z : Ωp × Ωp, 0 ≤ Pf z := by
        intro z
        rw [hPf_def]
        exact Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
      have hQf_nn : ∀ z : Ωp × Ωp, 0 ≤ Qf z := by
        intro z
        rw [hQf_def, hFtest_def]
        exact Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
      have hTf_nn : ∀ z : Ωp × Ωp, 0 ≤ Tf z := by
        intro z
        rw [hTf_def, hFtest_def]
        exact Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
      have hPf_le : ∀ z : Ωp × Ωp, Pf z ≤ Ddom z := by
        intro z
        rw [hPf_def, hDdom_def]
        refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) (hRterm z)) (hRterm z)
        refine (habs_sum (fun i j => (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r))))).trans ?_
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          hbnd_term z f hf ⟨i, j⟩))
      have hQf_le : ∀ z : Ωp × Ωp, Qf z ≤ Ddom z := by
        intro z
        rw [hQf_def, hFtest_def, hDdom_def]
        simp only [Fintype.sum_prod_type]
        refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) (hRterm z)) (hRterm z)
        refine (habs_sum (fun i j => σ z.1 i j * (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r))))).trans ?_
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          hbnd_termσ z f hf ⟨i, j⟩))
      have hTf_le : ∀ z : Ωp × Ωp, Tf z ≤ Ddom z := by
        intro z
        rw [hTf_def, hFtest_def, hDdom_def]
        simp only [Fintype.sum_prod_type]
        refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) (hRterm z)) (hRterm z)
        refine (habs_sum (fun i j => σ z.1 i j * a z.2 i j * (((n : ℝ) * (m : ℝ))⁻¹ *
          ((f (X z.1 i j) - f0 (X z.1 i j)) / (integratedSquaredError Px f f0 + r))))).trans ?_
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          hbnd_termσ₂ z f hf ⟨i, j⟩))
      have hPf_int : Integrable Pf (μ.prod μ) := by
        refine Integrable.mono' hDdom_int hmeasPf.aestronglyMeasurable ?_
        filter_upwards with z
        have h1 : ‖Pf z‖ = Pf z := by rw [Real.norm_eq_abs, abs_of_nonneg (hPf_nn z)]
        rw [h1]
        exact hPf_le z
      have hQf_int : Integrable Qf (μ.prod μ) := by
        refine Integrable.mono' hDdom_int hmeasQf.aestronglyMeasurable ?_
        filter_upwards with z
        have h1 : ‖Qf z‖ = Qf z := by rw [Real.norm_eq_abs, abs_of_nonneg (hQf_nn z)]
        rw [h1]
        exact hQf_le z
      have hTf_int : Integrable Tf (μ.prod μ) := by
        refine Integrable.mono' hDdom_int hmeasTf.aestronglyMeasurable ?_
        filter_upwards with z
        have h1 : ‖Tf z‖ = Tf z := by rw [Real.norm_eq_abs, abs_of_nonneg (hTf_nn z)]
        rw [h1]
        exact hTf_le z
      have hQ_eq : (∫ z : Ωp × Ωp, Qf z ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
            σ z.1 i j * (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f (X z.1 i j) - f0 (X z.1 i j)) /
                (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        simp only [hQf_def, hFtest_def, Fintype.sum_prod_type]
      have hP_eq : (∫ z : Ωp × Ωp, Pf z ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
            (a z.1 i j - a z.2 i j) * (((n : ℝ) * (m : ℝ))⁻¹ *
              ((f (X z.1 i j) - f0 (X z.1 i j)) /
                (integratedSquaredError Px f f0 + r)))|) ∂(μ.prod μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        simp only [hPf_def]
      have hPQ : (∫ z : Ωp × Ωp, Qf z ∂(μ.prod μ)) = ∫ z : Ωp × Ωp, Pf z ∂(μ.prod μ) := by
        rw [hQ_eq, hG1F1, ← hP_eq]
      have hAPcomp : (∫ z : Ωp × Ωp, AP z.1 ∂(μ.prod μ)) = ∫ ω, AP ω ∂μ := by
        have h := MeasureTheory.integral_prod (μ := μ) (ν := μ)
          (f := fun (z : Ωp × Ωp) => AP z.1) (hAP_int.comp_fst μ)
        rw [h]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
        simp
      have hQT : (∫ z : Ωp × Ωp, Qf z ∂(μ.prod μ))
          ≤ ∫ z : Ωp × Ωp, (AP z.1 + Tf z) ∂(μ.prod μ) := by
        refine integral_mono hQf_int ((hAP_int.comp_fst μ).add hTf_int) (fun z => ?_)
        have hz := h2_tri z.1 z.2
        simp only [hQf_def, hTf_def, hAP_def, hFtest_def, Fintype.sum_prod_type] at hz ⊢
        exact hz
      have hT : (∫ z : Ωp × Ωp, Tf z ∂(μ.prod μ)) = ∫ ω, AP ω ∂μ := by
        have hAP_nn : ∀ ω : Ωp, 0 ≤ AP ω :=
          fun ω => Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _))
        have hstep1 : (∫ z : Ωp × Ωp, Tf z ∂(μ.prod μ))
            = (∫⁻ z : Ωp × Ωp, ENNReal.ofReal (Tf z) ∂(μ.prod μ)).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall hTf_nn) hTf_int.aestronglyMeasurable
        have hstep2 : (∫⁻ z : Ωp × Ωp, ENNReal.ofReal (Tf z) ∂(μ.prod μ))
            = ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Tf (ω, ω')) ∂μ ∂μ :=
          MeasureTheory.lintegral_prod (fun z : Ωp × Ωp => ENNReal.ofReal (Tf z))
            hmeasTf.ennreal_ofReal.aemeasurable
        have hstep3 : (∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Tf (ω, ω')) ∂μ ∂μ)
            = ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Φtest (fun p : Fin n × Fin m => (σ ω p.1 p.2, X ω p.1 p.2))
                (fun p : Fin n × Fin m => a ω' p.1 p.2)) ∂μ ∂μ := by
          refine MeasureTheory.lintegral_congr (fun ω => ?_)
          refine MeasureTheory.lintegral_congr (fun ω' => ?_)
          simp only [hTf_def, hFtest_def, hΦtest_def]
        have hstep4 : (∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Φtest (fun p : Fin n × Fin m => (σ ω p.1 p.2, X ω p.1 p.2))
              (fun p : Fin n × Fin m => a ω' p.1 p.2)) ∂μ ∂μ)
            = ∫⁻ ω, ENNReal.ofReal (Φtest (fun p : Fin n × Fin m => (σ ω p.1 p.2, X ω p.1 p.2))
                (fun p : Fin n × Fin m => a ω p.1 p.2)) ∂μ :=
          hSigENN Φtest hΦtest_meas
            (fun q y => Real.iSup_nonneg (fun f => Real.iSup_nonneg (fun hf => abs_nonneg _)))
        have hstep5 : (∫⁻ ω, ENNReal.ofReal (Φtest (fun p : Fin n × Fin m => (σ ω p.1 p.2, X ω p.1 p.2))
              (fun p : Fin n × Fin m => a ω p.1 p.2)) ∂μ)
            = ∫⁻ ω, ENNReal.ofReal (AP ω) ∂μ := by
          refine MeasureTheory.lintegral_congr (fun ω => ?_)
          simp only [hAP_def, hΦtest_def, Fintype.sum_prod_type]
        have hstep6 : (∫⁻ ω, ENNReal.ofReal (AP ω) ∂μ).toReal = ∫ ω, AP ω ∂μ :=
          (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall hAP_nn) hAP_int.aestronglyMeasurable).symm
        rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6]
      have hPfFub : (∫ ω, ∫ ω', Pf (ω, ω') ∂μ ∂μ) = ∫ z : Ωp × Ωp, Pf z ∂(μ.prod μ) :=
        (MeasureTheory.integral_prod (μ := μ) (ν := μ)
          (f := fun (z : Ωp × Ωp) => Pf z) hPf_int).symm
      have hgL : (∫ ω, ∫ ω', (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|) ∂μ ∂μ)
          = ∫ ω, ∫ ω', Pf (ω, ω') ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ω' => ?_))
        rw [hPf_def]
      calc (∫ ω, ∫ ω', (⨆ f ∈ G, |∑ i : Fin n, ∑ j : Fin m,
            (a ω i j - a ω' i j) * (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)))|) ∂μ ∂μ)
          = ∫ z : Ωp × Ωp, Pf z ∂(μ.prod μ) := by rw [hgL, hPfFub]
        _ = ∫ z : Ωp × Ωp, Qf z ∂(μ.prod μ) := hPQ.symm
        _ ≤ ∫ z : Ωp × Ωp, (AP z.1 + Tf z) ∂(μ.prod μ) := hQT
        _ = ∫ z : Ωp × Ωp, AP z.1 ∂(μ.prod μ) + ∫ z : Ωp × Ωp, Tf z ∂(μ.prod μ) :=
            integral_add (hAP_int.comp_fst μ) hTf_int
        _ = ∫ ω, AP ω ∂μ + ∫ ω, AP ω ∂μ := by rw [hAPcomp, hT]
        _ = 2 * ∫ ω, AP ω ∂μ := by ring


    exact le_trans h1 h2
  simp only [hsum1, hsum2]
  exact hcore
  /- @proof-region region.target-node.session.88beaedfcc2c63f8 end -/

end
end Statlib.Imported

