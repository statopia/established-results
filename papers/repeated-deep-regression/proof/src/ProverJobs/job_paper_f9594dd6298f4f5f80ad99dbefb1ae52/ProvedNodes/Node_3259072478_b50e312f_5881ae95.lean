import Statlib.Nonparametric.Approximation.Metric
import Statlib.StatFoundation.BasicAnalysis.ENNRealBridge
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1888739706_99755842_0e969a67
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1980288874_66bbae27_9d26602d
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_223169480_64077207_1e780802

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
theorem statopia_math_node_3259072478_b50e312f : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 beta r : ℝ)
    (h𝓕meas : IsMeasurableClass 𝓕) (hf0meas : Measurable f0)
    (hb1 : 0 < b1)
    (hf0bound : ∀ x : 𝒳, |f0 x| ≤ b1)
    (h𝓕bound : IsUniformlyBoundedClass 𝓕 b1)
    (hbeta : 0 ≤ beta) (hr : 0 < r)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp)
    (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (a : Ωp → Fin n → Fin m → ℝ)
    (hXmeas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hameas : ∀ p : Fin n × Fin m, Measurable (fun ω => a ω p.1 p.2))
    (haintegrable : ∀ p : Fin n × Fin m, Integrable (fun ω => a ω p.1 p.2) μ)
    (hamean : ∀ p : Fin n × Fin m, ∫ ω, a ω p.1 p.2 ∂μ = 0)
    (habound : ∀ p : Fin n × Fin m, ∀ᵐ ω ∂μ, |a ω p.1 p.2| ≤ 2 * beta)
    (hpairindep : iIndepFun
      (fun p : Fin n × Fin m => fun ω => (a ω p.1 p.2, X ω p.1 p.2)) μ)
    (haindep : Indep
      (MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => a ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ)))
      (designBlock X) μ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (if hne : G.Nonempty then
        G.sup' hne (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            a ω i j * (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)|)
      else 0) ∂μ
      ≤ 4 * beta *
        ∫ ω, (if hne : G.Nonempty then
            ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n → Fin m → Bool,
                G.sup' hne (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))|)
          else 0) ∂μ := by
  /- @proof-region region.target-node.session.1d53624d47d2df3c begin -/
  intro n m hn hm 𝒳 h𝒳 Px 𝓕 f0 b1 beta r h𝓕meas hf0meas hb1 hf0bound h𝓕bound hbeta hr Ωp hΩp μ hμ
    X a hXmeas hameas haintegrable hamean habound hpairindep haindep G hG
  classical
  let u : (𝒳 → ℝ) → Ωp → Fin n × Fin m → ℝ := fun f ω p =>
    (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) / (integratedSquaredError Px f f0 + r)
  let A : Ωp → (𝒳 → ℝ) → ℝ := fun ω f =>
    |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      a ω i j * (f (X ω i j) - f0 (X ω i j)) /
        (integratedSquaredError Px f f0 + r)|
  let B : Ωp → (Fin n → Fin m → Bool) → (𝒳 → ℝ) → ℝ := fun ω σ f =>
    |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      repeatedMeasuresRademacherSign (σ i j) *
        ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r))|
  let L : Ωp → ℝ := fun ω => if hne : G.Nonempty then G.sup' hne (A ω) else 0
  let R : Ωp → ℝ := fun ω => if hne : G.Nonempty then
    ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
      ∑ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) else 0
  have hfmeas : ∀ f ∈ G, Measurable f := fun f hf => h𝓕meas f (hG f hf)
  have hfbound : ∀ f ∈ G, ∀ x : 𝒳, |f x| ≤ b1 := fun f hf x => h𝓕bound f (hG f hf) x
  have hubound : ∀ f ∈ G, ∀ (ω : Ωp) (p : Fin n × Fin m), |u f ω p| ≤ 2 * b1 / r := by
    intro f hf ω p
    have hC0 : 0 ≤ integratedSquaredError Px f f0 :=
      Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
    have hden : 0 < integratedSquaredError Px f f0 + r := by linarith
    have hpt : |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)| ≤ 2 * b1 := by
      have h1 := hfbound f hf (X ω p.1 p.2)
      have h2 := hf0bound (X ω p.1 p.2)
      have h3 : |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)| ≤
          |f (X ω p.1 p.2)| + |f0 (X ω p.1 p.2)| := by
        have hh := abs_add_le (f (X ω p.1 p.2)) (-(f0 (X ω p.1 p.2)))
        rwa [abs_neg, ← sub_eq_add_neg] at hh
      linarith
    have hkey : |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)| * r ≤
        (2 * b1) * (integratedSquaredError Px f f0 + r) := by
      have h4 : |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)| * r ≤ (2 * b1) * r :=
        mul_le_mul_of_nonneg_right hpt (le_of_lt hr)
      have h5 : (2 * b1) * r ≤ (2 * b1) * (integratedSquaredError Px f f0 + r) := by
        have h6 : 0 ≤ 2 * b1 := by linarith
        exact mul_le_mul_of_nonneg_left (by linarith) h6
      linarith
    simp only [u]
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hr]
    exact hkey
  have hbddall : ∀ᵐ ω ∂μ, ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta :=
    MeasureTheory.ae_all_iff.2 habound
  have hsupmeas : ∀ (S : Finset (𝒳 → ℝ)) (hS : S.Nonempty) (ψ : (𝒳 → ℝ) → Ωp → ℝ),
      (∀ f ∈ S, Measurable (ψ f)) → Measurable (fun ω => S.sup' hS (fun f => ψ f ω)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
    | insert a s ha ih =>
        intro hS ψ hψ
        rcases s.eq_empty_or_nonempty with hs | hs
        · subst hs
          have hstep : (fun ω => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f ω))
              = fun ω => ψ a ω := by
            funext ω
            refine le_antisymm ?_ ?_
            · rw [Finset.sup'_le_iff]
              intro b hb
              rw [Finset.mem_insert] at hb
              rcases hb with rfl | hb
              · exact le_rfl
              · exact absurd hb (by simp)
            · exact Finset.le_sup'_of_le (fun f => ψ f ω) (Finset.mem_insert_self a ∅) le_rfl
          rw [hstep]
          exact hψ a (by simp)
        · have hstep : (fun ω => (insert a s).sup' hS (fun f => ψ f ω))
              = fun ω => ψ a ω ⊔ s.sup' hs (fun f => ψ f ω) := by
            funext ω
            rw [Finset.sup'_insert hs]
          rw [hstep]
          have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
          have h2 : Measurable (fun ω => s.sup' hs (fun f => ψ f ω)) :=
            ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
          exact h1.max h2
  have hinA : ∀ f ∈ G, Measurable (fun ω => A ω f) := by
    intro f hf
    have hbase : ∀ (i : Fin n) (j : Fin m), Measurable
        (fun ω => a ω i j * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)) := by
      intro i j
      have h1 : Measurable (fun ω => a ω i j) := hameas (i, j)
      have h2 : Measurable (fun ω => f (X ω i j)) := (hfmeas f hf).comp (hXmeas (i, j))
      have h3 : Measurable (fun ω => f0 (X ω i j)) := hf0meas.comp (hXmeas (i, j))
      exact (h1.mul (h2.sub h3)).div_const _
    have hsum : Measurable (fun ω => ∑ i : Fin n, ∑ j : Fin m,
        a ω i j * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact Finset.measurable_sum _ (fun j _ => hbase i j)
    exact (measurable_const.mul hsum).abs
  have hinB : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), f ∈ G → Measurable (fun ω => B ω σ f) := by
    intro σ f hf
    have hbase : ∀ (i : Fin n) (j : Fin m), Measurable
        (fun ω => repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r))) := by
      intro i j
      have h2 : Measurable (fun ω => f (X ω i j)) := (hfmeas f hf).comp (hXmeas (i, j))
      have h3 : Measurable (fun ω => f0 (X ω i j)) := hf0meas.comp (hXmeas (i, j))
      exact measurable_const.mul ((h2.sub h3).div_const _)
    have hsum : Measurable (fun ω => ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r))) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact Finset.measurable_sum _ (fun j _ => hbase i j)
    exact (measurable_const.mul hsum).abs
  have hLm : Measurable L := by
    by_cases hne : G.Nonempty
    · have h : Measurable (fun ω => G.sup' hne (fun f => A ω f)) :=
        hsupmeas G hne (fun f ω => A ω f) hinA
      have heq : (fun ω => (if h : G.Nonempty then G.sup' h (A ω) else 0))
          = fun ω => G.sup' hne (fun f => A ω f) := by
        funext ω
        exact dif_pos hne
      show Measurable (fun ω => (if h : G.Nonempty then G.sup' h (A ω) else 0))
      rw [heq]
      exact h
    · have heq : (fun ω => (if h : G.Nonempty then G.sup' h (A ω) else 0))
          = fun ω => (0 : ℝ) := by
        funext ω
        exact dif_neg hne
      show Measurable (fun ω => (if h : G.Nonempty then G.sup' h (A ω) else 0))
      rw [heq]
      exact measurable_const
  have hRm : Measurable R := by
    by_cases hne : G.Nonempty
    · have hsup : ∀ σ : Fin n → Fin m → Bool, Measurable (fun ω => G.sup' hne (fun f => B ω σ f)) := by
        intro σ
        exact hsupmeas G hne (fun f ω => B ω σ f) (fun f hf => hinB σ f hf)
      have hsum : Measurable (fun ω => ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => B ω σ f)) :=
        Finset.measurable_sum _ (fun σ _ => hsup σ)
      have h : Measurable (fun ω => ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => B ω σ f)) :=
        measurable_const.mul hsum
      have heq : (fun ω => (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' h (fun f => B ω σ f) else 0))
          = fun ω => ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => B ω σ f) := by
        funext ω
        exact dif_pos hne
      show Measurable (fun ω => (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' h (fun f => B ω σ f) else 0))
      rw [heq]
      exact h
    · have heq : (fun ω => (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' h (fun f => B ω σ f) else 0))
          = fun ω => (0 : ℝ) := by
        funext ω
        exact dif_neg hne
      show Measurable (fun ω => (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' h (fun f => B ω σ f) else 0))
      rw [heq]
      exact measurable_const
  have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hLbound : ∀ᵐ ω ∂μ, ‖L ω‖ ≤ 4 * beta * b1 / r := by
    filter_upwards [hbddall] with ω hω
    have hβ : (0 : ℝ) ≤ 2 * beta := by linarith
    by_cases hne : G.Nonempty
    · have hterm : ∀ f ∈ G, A ω f ≤ 4 * beta * b1 / r := by
        intro f hf
        have h1 : |∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
            ≤ ∑ i : Fin n, ∑ j : Fin m, |a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| := by
          calc |∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
              ≤ ∑ i : Fin n, |∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, ∑ j : Fin m, |a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| :=
                Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        have h2 : ∑ i : Fin n, ∑ j : Fin m, |a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
            ≤ ∑ i : Fin n, ∑ j : Fin m, 2 * beta * (2 * b1 / r) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [mul_div_assoc, abs_mul]
          exact mul_le_mul (hω (i, j)) (hubound f hf ω (i, j)) (abs_nonneg _) hβ
        have h3 : ∑ i : Fin n, ∑ j : Fin m, 2 * beta * (2 * b1 / r)
            = (n : ℝ) * (m : ℝ) * (2 * beta * (2 * b1 / r)) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        have hS : |∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
            ≤ (n : ℝ) * (m : ℝ) * (2 * beta * (2 * b1 / r)) := by
          rw [← h3]
          exact le_trans h1 h2
        have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
        show |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| ≤ 4 * beta * b1 / r
        rw [abs_mul, abs_of_pos hM]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * beta * (2 * b1 / r))) :=
              mul_le_mul_of_nonneg_left hS (le_of_lt hM)
          _ = 2 * beta * (2 * b1 / r) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnmpos), one_mul]
          _ = 4 * beta * b1 / r := by ring
      have hle : G.sup' hne (A ω) ≤ 4 * beta * b1 / r := by
        rw [Finset.sup'_le_iff]
        exact hterm
      have hnn : 0 ≤ G.sup' hne (A ω) := by
        obtain ⟨g, hg⟩ := hne
        exact Finset.le_sup'_of_le (A ω) hg (abs_nonneg _)
      have hLval : L ω = G.sup' hne (A ω) := by
        show (if h : G.Nonempty then G.sup' h (A ω) else 0) = G.sup' hne (A ω)
        rw [dif_pos hne]
      rw [hLval, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    · have hLval : L ω = 0 := by
        show (if h : G.Nonempty then G.sup' h (A ω) else 0) = 0
        rw [dif_neg hne]
      rw [hLval, norm_zero]
      exact div_nonneg (by nlinarith [hbeta, hb1]) (le_of_lt hr)
  have hRbound : ∀ᵐ ω ∂μ, ‖R ω‖ ≤ 2 * b1 / r := by
    apply Filter.Eventually.of_forall
    intro ω
    have hq : (0 : ℝ) ≤ 2 * b1 / r := div_nonneg (by linarith) (le_of_lt hr)
    have hcardpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
      have hc0 : 0 < Fintype.card (Fin n → Fin m → Bool) := Fintype.card_pos_iff.2 ⟨fun _ _ => true⟩
      exact_mod_cast hc0
    by_cases hne : G.Nonempty
    · have hB : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), f ∈ G → B ω σ f ≤ 2 * b1 / r := by
        intro σ f hf
        have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
        have hsign : ∀ (i : Fin n) (j : Fin m), |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
          intro i j
          simp only [repeatedMeasuresRademacherSign]
          split <;> simp
        have h1 : |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|
            ≤ ∑ i : Fin n, ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))| := by
          calc |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|
              ≤ ∑ i : Fin n, |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))| :=
                Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        have h2 : ∑ i : Fin n, ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|
            ≤ ∑ i : Fin n, ∑ j : Fin m, 2 * b1 / r := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [abs_mul, hsign i j, one_mul]
          exact hubound f hf ω (i, j)
        have h3 : ∑ i : Fin n, ∑ j : Fin m, 2 * b1 / r = (n : ℝ) * (m : ℝ) * (2 * b1 / r) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        have hS : |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|
            ≤ (n : ℝ) * (m : ℝ) * (2 * b1 / r) := by
          rw [← h3]
          exact le_trans h1 h2
        show |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))| ≤ 2 * b1 / r
        rw [abs_mul, abs_of_pos hM]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1 / r)) :=
              mul_le_mul_of_nonneg_left hS (le_of_lt hM)
          _ = 2 * b1 / r := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnmpos), one_mul]
      have hsup : ∀ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) ≤ 2 * b1 / r := by
        intro σ
        rw [Finset.sup'_le_iff]
        exact hB σ
      have hsumle : ∑ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) ≤ ∑ _σ : Fin n → Fin m → Bool, (2 * b1 / r) :=
        Finset.sum_le_sum (fun σ _ => hsup σ)
      have hsumval : ∑ _σ : Fin n → Fin m → Bool, (2 * b1 / r) = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1 / r) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnn : 0 ≤ ∑ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) := by
        refine Finset.sum_nonneg (fun σ _ => ?_)
        obtain ⟨g, hg⟩ := hne
        exact Finset.le_sup'_of_le (B ω σ) hg (abs_nonneg _)
      have hRval : R ω = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) := by
        show (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, G.sup' h (B ω σ) else 0) = _
        rw [dif_pos hne]
      rw [hRval, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hnn)]
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans hsumle (le_of_eq hsumval)) (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcardpos), one_mul]
    · have hRval : R ω = 0 := by
        show (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, G.sup' h (B ω σ) else 0) = 0
        rw [dif_neg hne]
      rw [hRval, norm_zero]
      exact hq
  have hLint : Integrable L μ :=
    Integrable.of_bound hLm.aestronglyMeasurable (4 * beta * b1 / r) hLbound
  have hRint : Integrable R μ :=
    Integrable.of_bound hRm.aestronglyMeasurable (2 * b1 / r) hRbound
  have hLnn : ∀ ω, 0 ≤ L ω := by
    intro ω
    by_cases hne : G.Nonempty
    · have hval : L ω = G.sup' hne (A ω) := by
        show (if h : G.Nonempty then G.sup' h (A ω) else 0) = G.sup' hne (A ω)
        rw [dif_pos hne]
      rw [hval]
      obtain ⟨g, hg⟩ := hne
      exact Finset.le_sup'_of_le (A ω) hg (abs_nonneg _)
    · have hval : L ω = 0 := by
        show (if h : G.Nonempty then G.sup' h (A ω) else 0) = 0
        rw [dif_neg hne]
      rw [hval]
  have hRnn : ∀ ω, 0 ≤ R ω := by
    intro ω
    by_cases hne : G.Nonempty
    · have hval : R ω = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' hne (B ω σ) := by
        show (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' h (B ω σ) else 0) = _
        rw [dif_pos hne]
      rw [hval]
      refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun σ _ => ?_))
      obtain ⟨g, hg⟩ := hne
      exact Finset.le_sup'_of_le (B ω σ) hg (abs_nonneg _)
    · have hval : R ω = 0 := by
        show (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' h (B ω σ) else 0) = 0
        rw [dif_neg hne]
      rw [hval]
  have hmeanid : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
      ∫ ω', ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)) ∂μ
        = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            a ω i j * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) := by
    intro ω f
    have hint : ∀ (i : Fin n) (j : Fin m), Integrable (fun ω' : Ωp =>
        (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r))) μ := by
      intro i j
      exact ((integrable_const (a ω i j)).sub (haintegrable (i, j))).mul_const _
    have hpair : ∀ (i : Fin n) (j : Fin m),
        ∫ ω', (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)) ∂μ
          = a ω i j * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) := by
      intro i j
      have h1 : ∫ ω', (a ω i j - a ω' i j) *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)) ∂μ
          = ∫ ω', (a ω i j * ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))
              - a ω' i j * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))) ∂μ := by
        congr 1
        funext ω'
        ring
      have hc : ∫ ω', a ω i j *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)) ∂μ
          = a ω i j * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) := by
        have huniv : μ.real (Set.univ : Set Ωp) = 1 := by
          rw [Measure.real, hμ.measure_univ]
          simp
        rw [integral_const, huniv, one_smul]
      have hd : ∫ ω', a ω' i j *
            ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)) ∂μ = 0 := by
        rw [integral_mul_const, hamean (i, j), zero_mul]
      rw [h1, integral_sub (integrable_const _) ((haintegrable (i, j)).mul_const _), hc, hd, sub_zero]
    have hstep1 : ∫ ω', ∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)) ∂μ
        = ∑ i : Fin n, ∫ ω', ∑ j : Fin m,
            (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) ∂μ := by
      rw [integral_finset_sum]
      intro i _
      exact integrable_finset_sum Finset.univ (fun j _ => hint i j)
    have hstep2 : ∀ i : Fin n,
        ∫ ω', ∑ j : Fin m, (a ω i j - a ω' i j) *
            ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) ∂μ
          = ∑ j : Fin m, a ω i j * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)) := by
      intro i
      rw [integral_finset_sum]
      · exact Finset.sum_congr rfl (fun j _ => hpair i j)
      · intro j _
        exact hint i j
    rw [integral_const_mul, hstep1]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hstep2 i)
  have hsymm : ∫ ω, L ω ∂μ ≤ 4 * beta * ∫ ω, R ω ∂μ := by
    by_cases hne : G.Nonempty
    · have hghost : ∀ ω : Ωp, L ω ≤ ∫ ω', G.sup' hne (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r))|) ∂μ := by
        intro ω
        have hmeas : ∀ f ∈ G, Measurable (fun ω' : Ωp =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|) := by
          intro f hf
          have hbase : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω' : Ωp =>
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))) := by
            intro i j
            exact (measurable_const.sub (hameas (i, j))).mul_const _
          have hsum := Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
            Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => hbase i j))
          exact (measurable_const.mul hsum).abs
        have hsupint : Integrable (fun ω' : Ωp => G.sup' hne (fun f =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|)) μ := by
          refine Integrable.of_bound
            (hsupmeas G hne (fun f ω' => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|) hmeas).aestronglyMeasurable
            (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (|a ω i j| + 2 * beta) * (2 * b1 / r)) ?_
          filter_upwards [hbddall] with ω' hω'
          have hpt : ∀ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|
              ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
            intro f hf
            have h1 : |∑ i : Fin n, ∑ j : Fin m,
                  (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))|
                ≤ ∑ i : Fin n, ∑ j : Fin m, |(a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))| := by
              calc |∑ i : Fin n, ∑ j : Fin m, (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|
                  ≤ ∑ i : Fin n, |∑ j : Fin m, (a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i : Fin n, ∑ j : Fin m, |(a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))| :=
                    Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
            have h2 : ∑ i : Fin n, ∑ j : Fin m, |(a ω i j - a ω' i j) *
                  ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))|
                ≤ ∑ i : Fin n, ∑ j : Fin m, (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
              rw [abs_mul]
              refine mul_le_mul ?_ (hubound f hf ω (i, j)) (abs_nonneg _) (by positivity)
              calc |a ω i j - a ω' i j| ≤ |a ω i j| + |a ω' i j| := by
                    have hh := abs_add_le (a ω i j) (-(a ω' i j))
                    rwa [abs_neg, ← sub_eq_add_neg] at hh
                _ ≤ |a ω i j| + 2 * beta := by linarith [hω' (i, j)]
            have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
            rw [abs_mul, abs_of_pos hM]
            exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hM)
          have hle : G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|)
              ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
            rw [Finset.sup'_le_iff]
            exact hpt
          have hnn : 0 ≤ G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|) := by
            obtain ⟨g, hg⟩ := hne
            exact Finset.le_sup'_of_le _ hg (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hle
        rw [show L ω = G.sup' hne (A ω) from by
          show (if h : G.Nonempty then G.sup' h (A ω) else 0) = G.sup' hne (A ω)
          rw [dif_pos hne]]
        rw [Finset.sup'_le_iff]
        intro f hf
        have hintf : Integrable (fun ω' : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m, (a ω i j - a ω' i j) *
              ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))) μ := by
          refine Integrable.const_mul ?_ _
          exact integrable_finset_sum Finset.univ (fun i _ =>
            integrable_finset_sum Finset.univ (fun j _ =>
              ((integrable_const (a ω i j)).sub (haintegrable (i, j))).mul_const _))
        have h1 : A ω f ≤ ∫ ω', |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r))| ∂μ := by
          have hEq : A ω f = |∫ ω', ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r)) ∂μ| := by
            show |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              a ω i j * (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r)| = _
            rw [hmeanid ω f]
            simp only [mul_div_assoc]
          rw [hEq]
          simpa only [Real.norm_eq_abs] using
            abs_integral_le_integral_abs (μ := μ) (f := fun ω' : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, (a ω i j - a ω' i j) *
                ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r)))
        have h2 : ∫ ω', |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))| ∂μ
            ≤ ∫ ω', G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|) ∂μ := by
          refine integral_mono_ae hintf.abs hsupint ?_
          filter_upwards with ω'
          exact Finset.le_sup'_of_le _ hf le_rfl
        linarith
      let S : Ωp → Ωp → ℝ := fun ω ω' => G.sup' hne (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r))|)
      let T : Ωp → Ωp → ℝ := fun ω ω' =>
        ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|)
      have hsup'_mul : ∀ (c : ℝ), 0 < c → ∀ (φ : (𝒳 → ℝ) → ℝ),
          G.sup' hne (fun f => c * φ f) = c * G.sup' hne φ := by
        intro c hc φ
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          intro f hf
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' φ hf) (le_of_lt hc)
        · obtain ⟨b, hb, hbsup⟩ := (Finset.le_sup'_iff hne).1 (le_refl (G.sup' hne φ))
          exact Finset.le_sup'_of_le (fun f => c * φ f) hb
            (mul_le_mul_of_nonneg_left hbsup (le_of_lt hc))
      have hRform : ∀ ω : Ωp, R ω = ((n : ℝ) * (m : ℝ))⁻¹ *
          (((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|)) := by
        intro ω
        have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
        have hstep : ∀ σ : Fin n → Fin m → Bool,
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|)
            = ((n : ℝ) * (m : ℝ))⁻¹ * G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|) := by
          intro σ
          have h0 := hsup'_mul ((n : ℝ) * (m : ℝ))⁻¹ hM
            (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
              ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|)
          rw [← h0]
          exact Finset.sup'_congr hne rfl (fun f _ => by rw [abs_mul, abs_of_pos hM])
        have hRdef : R ω = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
                ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|) :=
          dif_pos hne
        rw [hRdef]
        rw [Finset.sum_congr rfl (fun σ _ => hstep σ), ← Finset.mul_sum]
        ring
      have hsplit : ∀ g : Fin n × Fin m → ℝ,
          (∑ p : Fin n × Fin m, g p) = ∑ i : Fin n, ∑ j : Fin m, g (i, j) := by
        intro g
        rw [← Finset.univ_product_univ, Finset.sum_product]
      have hcard : Fintype.card (Fin n × Fin m → Bool) = Fintype.card (Fin n → Fin m → Bool) :=
        Fintype.card_congr (Equiv.curry (Fin n) (Fin m) Bool)
      have hcube : ∀ (Ψ : (Fin n × Fin m → Bool) → (𝒳 → ℝ) → ℝ),
          (∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => Ψ τ f))
            = ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => Ψ (fun p => σ p.1 p.2) f) := by
        intro Ψ
        exact (Equiv.sum_comp (Equiv.curry (Fin n) (Fin m) Bool).symm
          (fun τ : Fin n × Fin m → Bool => G.sup' hne (fun f => Ψ τ f))).symm
      have hSprod : ∀ (ω ω' : Ωp), S ω ω' = G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ p : Fin n × Fin m, (a ω p.1 p.2 - a ω' p.1 p.2) *
            ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r))|) := by
        intro ω ω'
        refine Finset.sup'_congr hne rfl (fun f _ => ?_)
        rw [hsplit (fun p => (a ω p.1 p.2 - a ω' p.1 p.2) *
          ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))]
      have hRprod : ∀ ω : Ωp, R ω = ((n : ℝ) * (m : ℝ))⁻¹ *
          (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r))|)) := by
        intro ω
        have hcubeR : (∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|))
            = ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r))|) := by
          have hA : (∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|))
              = ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
                repeatedMeasuresRademacherSign (σ p.1 p.2) *
                  ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|) := by
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            refine Finset.sup'_congr hne rfl (fun f _ => ?_)
            exact congrArg abs (hsplit (fun p => repeatedMeasuresRademacherSign (σ p.1 p.2) *
              ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r)))).symm
          rw [hA, ← hcube (fun τ f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
            ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r))|)]
        rw [hRform ω, ← hcard, hcubeR]
      have hTprod : ∀ (ω ω' : Ωp), T ω ω' = ((n : ℝ) * (m : ℝ))⁻¹ *
          (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * (a ω p.1 p.2 - a ω' p.1 p.2) *
                ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|)) := by
        intro ω ω'
        have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
        have hTdef : T ω ω' = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
                (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|) := rfl
        rw [hTdef]
        have hstep : ∀ σ : Fin n → Fin m → Bool,
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|)
            = ((n : ℝ) * (m : ℝ))⁻¹ * G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|) := by
          intro σ
          have h0 := hsup'_mul ((n : ℝ) * (m : ℝ))⁻¹ hM
            (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
              (a ω i j - a ω' i j) * ((f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r))|)
          rw [← h0]
          exact Finset.sup'_congr hne rfl (fun f _ => by rw [abs_mul, abs_of_pos hM])
        rw [Finset.sum_congr rfl (fun σ _ => hstep σ), ← Finset.mul_sum]
        have hcubeT : (∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|))
            = ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * (a ω p.1 p.2 - a ω' p.1 p.2) *
                ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|) := by
          have hA : (∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                  ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))|))
              = ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |∑ p : Fin n × Fin m,
                repeatedMeasuresRademacherSign (σ p.1 p.2) * (a ω p.1 p.2 - a ω' p.1 p.2) *
                  ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|) := by
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            refine Finset.sup'_congr hne rfl (fun f _ => ?_)
            exact congrArg abs (hsplit (fun p => repeatedMeasuresRademacherSign (σ p.1 p.2) *
              (a ω p.1 p.2 - a ω' p.1 p.2) * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r)))).symm
          rw [hA, ← hcube (fun τ f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
            (a ω p.1 p.2 - a ω' p.1 p.2) * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r))|)]
        rw [hcubeT, ← hcard]
        ring
      have hJ : Integrable (fun q : Ωp × Ωp => S q.1 q.2) (μ.prod μ) := by
        have hsupmeas2 : ∀ (S' : Finset (𝒳 → ℝ)) (hS : S'.Nonempty)
            (ψ : (𝒳 → ℝ) → Ωp × Ωp → ℝ),
            (∀ f ∈ S', Measurable (ψ f)) → Measurable (fun q => S'.sup' hS (fun f => ψ f q)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
          | insert a s ha ih =>
              intro hS ψ hψ
              rcases s.eq_empty_or_nonempty with hs | hs
              · subst hs
                have hstep : (fun q => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f q))
                    = fun q => ψ a q := by
                  funext q
                  refine le_antisymm ?_ ?_
                  · rw [Finset.sup'_le_iff]
                    intro b hb
                    rw [Finset.mem_insert] at hb
                    rcases hb with rfl | hb
                    · exact le_rfl
                    · exact absurd hb (by simp)
                  · exact Finset.le_sup'_of_le (fun f => ψ f q) (Finset.mem_insert_self a ∅) le_rfl
                rw [hstep]
                exact hψ a (by simp)
              · have hstep : (fun q => (insert a s).sup' hS (fun f => ψ f q))
                    = fun q => ψ a q ⊔ s.sup' hs (fun f => ψ f q) := by
                  funext q
                  rw [Finset.sup'_insert hs]
                rw [hstep]
                have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
                have h2 : Measurable (fun q => s.sup' hs (fun f => ψ f q)) :=
                  ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
                exact h1.max h2
        have hinner : ∀ f ∈ G, Measurable (fun q : Ωp × Ωp => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m, (a q.1 i j - a q.2 i j) *
              ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))|) := by
          intro f hf
          have hbase : ∀ (i : Fin n) (j : Fin m), Measurable (fun q : Ωp × Ωp =>
              (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))) := by
            intro i j
            have h1 : Measurable (fun q : Ωp × Ωp => a q.1 i j) :=
              (hameas (i, j)).comp measurable_fst
            have h2 : Measurable (fun q : Ωp × Ωp => a q.2 i j) :=
              (hameas (i, j)).comp measurable_snd
            have h3 : Measurable (fun q : Ωp × Ωp => (f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r)) :=
              ((((hfmeas f hf).comp (hXmeas (i, j))).comp measurable_fst).sub
                ((hf0meas.comp (hXmeas (i, j))).comp measurable_fst)).div_const _
            exact (h1.sub h2).mul h3
          have hsum : Measurable (fun q : Ωp × Ωp => ∑ i : Fin n, ∑ j : Fin m,
              (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))) := by
            refine Finset.measurable_sum _ (fun i _ => ?_)
            exact Finset.measurable_sum _ (fun j _ => hbase i j)
          exact (measurable_const.mul hsum).abs
        have hinS : Measurable (fun q : Ωp × Ωp => S q.1 q.2) :=
          hsupmeas2 G hne (fun f q => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
              (integratedSquaredError Px f f0 + r))|) hinner
        have hpt : ∀ q : Ωp × Ωp, (∀ p : Fin n × Fin m, |a q.1 p.1 p.2| ≤ 2 * beta) →
            (∀ p : Fin n × Fin m, |a q.2 p.1 p.2| ≤ 2 * beta) →
            |S q.1 q.2| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (4 * beta) * (2 * b1 / r) := by
          intro q hq1 hq2
          have hsup : ∀ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))|
              ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (4 * beta) * (2 * b1 / r) := by
            intro f hf
            have hterms : ∀ (i : Fin n) (j : Fin m),
                |(a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))| ≤ (4 * beta) * (2 * b1 / r) := by
              intro i j
              have hc : |a q.1 i j - a q.2 i j| ≤ 4 * beta := by
                have h3 : |a q.1 i j - a q.2 i j| ≤ |a q.1 i j| + |a q.2 i j| := by
                  simpa [sub_eq_add_neg] using abs_add_le (a q.1 i j) (-(a q.2 i j))
                linarith [hq1 (i, j), hq2 (i, j)]
              have hu : |(f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r)| ≤ 2 * b1 / r := hubound f hf q.1 (i, j)
              rw [abs_mul]
              exact mul_le_mul hc hu (abs_nonneg _) (by linarith)
            calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))|
                = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
                  (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))| := by
                  rw [abs_mul, abs_of_pos (inv_pos.2 hnmpos)]
              _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  |(a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))| := by
                refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.2 hnmpos))
                calc |∑ i : Fin n, ∑ j : Fin m,
                      (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                        (integratedSquaredError Px f f0 + r))|
                    ≤ ∑ i : Fin n, |∑ j : Fin m,
                        (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                          (integratedSquaredError Px f f0 + r))| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                        |(a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                          (integratedSquaredError Px f f0 + r))| :=
                      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  (4 * beta) * (2 * b1 / r) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
                  Finset.sum_le_sum (fun j _ => hterms i j))) (le_of_lt (inv_pos.2 hnmpos))
          have hSnn : 0 ≤ S q.1 q.2 := by
            obtain ⟨f₀, hf₀⟩ := hne
            have h1 : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (a q.1 i j - a q.2 i j) * ((f₀ (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f₀ f0 + r))| ≤ S q.1 q.2 :=
              Finset.le_sup'_of_le (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|) hf₀ le_rfl
            linarith [abs_nonneg (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (a q.1 i j - a q.2 i j) * ((f₀ (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f₀ f0 + r))), h1]
          rw [abs_of_nonneg hSnn]
          exact (Finset.sup'_le_iff hne _).2 hsup
        refine Integrable.of_bound hinS.aestronglyMeasurable
          (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r)) ?_
        have hpt1 : ∀ᵐ q : Ωp × Ωp ∂(μ.prod μ), ∀ p : Fin n × Fin m, |a q.1 p.1 p.2| ≤ 2 * beta := by
          rw [MeasureTheory.ae_iff]
          have hset : {q : Ωp × Ωp | ¬ ∀ p : Fin n × Fin m, |a q.1 p.1 p.2| ≤ 2 * beta}
              = {ω : Ωp | ¬ ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta} ×ˢ (Set.univ : Set Ωp) := by
            ext q
            simp
          rw [hset, MeasureTheory.Measure.prod_prod, MeasureTheory.ae_iff.1 hbddall, zero_mul]
        have hpt2 : ∀ᵐ q : Ωp × Ωp ∂(μ.prod μ), ∀ p : Fin n × Fin m, |a q.2 p.1 p.2| ≤ 2 * beta := by
          rw [MeasureTheory.ae_iff]
          have hset : {q : Ωp × Ωp | ¬ ∀ p : Fin n × Fin m, |a q.2 p.1 p.2| ≤ 2 * beta}
              = (Set.univ : Set Ωp) ×ˢ {ω : Ωp | ¬ ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta} := by
            ext q
            simp
          rw [hset, MeasureTheory.Measure.prod_prod, MeasureTheory.ae_iff.1 hbddall, mul_zero]
        filter_upwards [hpt1, hpt2] with q h1 h2
        simpa using hpt q h1 h2
      have hInt1 : Integrable (fun ω => ∫ ω', S ω ω' ∂μ) μ :=
        MeasureTheory.Integrable.integral_prod_left hJ
      have hcoordIndep : ∀ p : Fin n × Fin m,
          Indep (MeasurableSpace.comap (fun ω => a ω p.1 p.2)
              (inferInstance : MeasurableSpace ℝ))
            (MeasurableSpace.comap (fun ω => X ω p.1 p.2)
              (inferInstance : MeasurableSpace 𝒳)) μ := by
        intro p s t hs ht
        have hA : MeasurableSet[MeasurableSpace.comap
            (fun ω => fun p' : Fin n × Fin m => a ω p'.1 p'.2)
            (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ))] s := by
          obtain ⟨s', hs', rfl⟩ := (MeasurableSpace.measurableSet_comap).1 hs
          exact (MeasurableSpace.measurableSet_comap).2
            ⟨(fun v : Fin n × Fin m → ℝ => v p) ⁻¹' s', (measurable_pi_apply p) hs', rfl⟩
        have hB : MeasurableSet[designBlock X] t := by
          obtain ⟨t', ht', rfl⟩ := (MeasurableSpace.measurableSet_comap).1 ht
          exact (MeasurableSpace.measurableSet_comap).2
            ⟨(fun v : Fin n × Fin m → 𝒳 => v p) ⁻¹' t', (measurable_pi_apply p) ht', rfl⟩
        exact haindep s t hA hB
      have hmapF : ∀ p : Fin n × Fin m,
          μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))
            = (μ.map (fun ω => a ω p.1 p.2)).prod (μ.map (fun ω => X ω p.1 p.2)) := by
        haveI := hμ
        intro p
        exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (hameas p).aemeasurable (hXmeas p).aemeasurable).1 (hcoordIndep p)
      have hρeq : Measure.pi (fun p : Fin n × Fin m =>
            (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))).prod
              (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))))
          = Measure.pi (fun p : Fin n × Fin m =>
              ((μ.map (fun ω => a ω p.1 p.2)).prod (μ.map (fun ω => X ω p.1 p.2))).prod
                ((μ.map (fun ω => a ω p.1 p.2)).prod (μ.map (fun ω => X ω p.1 p.2)))) := by
        simp only [hmapF]
      have hΦmeas : Measurable (Function.uncurry
          (fun (v : Fin n × Fin m → ℝ) (y : Fin n × Fin m → 𝒳) =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, v p *
              ((f (y p) - f0 (y p)) /
                (integratedSquaredError Px f f0 + r))|))) := by
        have hsup4 : ∀ (S' : Finset (𝒳 → ℝ)) (hS : S'.Nonempty)
            (ψ : (𝒳 → ℝ) → ((Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳)) → ℝ),
            (∀ f ∈ S', Measurable (ψ f)) → Measurable (fun w => S'.sup' hS (fun f => ψ f w)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
          | insert a s ha ih =>
              intro hS ψ hψ
              rcases s.eq_empty_or_nonempty with hs | hs
              · subst hs
                have hstep : (fun w => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f w))
                    = fun w => ψ a w := by
                  funext w
                  refine le_antisymm ?_ ?_
                  · rw [Finset.sup'_le_iff]
                    intro b hb
                    rw [Finset.mem_insert] at hb
                    rcases hb with rfl | hb
                    · exact le_rfl
                    · exact absurd hb (by simp)
                  · exact Finset.le_sup'_of_le (fun f => ψ f w) (Finset.mem_insert_self a ∅) le_rfl
                rw [hstep]
                exact hψ a (by simp)
              · have hstep : (fun w => (insert a s).sup' hS (fun f => ψ f w))
                    = fun w => ψ a w ⊔ s.sup' hs (fun f => ψ f w) := by
                  funext w
                  rw [Finset.sup'_insert hs]
                rw [hstep]
                have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
                have h2 : Measurable (fun w => s.sup' hs (fun f => ψ f w)) :=
                  ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
                exact h1.max h2
        have hbase : ∀ f ∈ G, Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, w.1 p *
              ((f (w.2 p) - f0 (w.2 p)) /
                (integratedSquaredError Px f f0 + r))|) := by
          intro f hf
          have hterm : ∀ p : Fin n × Fin m, Measurable
              (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) => w.1 p *
                ((f (w.2 p) - f0 (w.2 p)) /
                  (integratedSquaredError Px f f0 + r))) := by
            intro p
            have h1 : Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) => w.1 p) :=
              (measurable_pi_apply p).comp measurable_fst
            have h2 : Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
                f (w.2 p)) :=
              (hfmeas f hf).comp ((measurable_pi_apply p).comp measurable_snd)
            have h3 : Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
                f0 (w.2 p)) :=
              hf0meas.comp ((measurable_pi_apply p).comp measurable_snd)
            exact h1.mul ((h2.sub h3).div_const _)
          have hsum : Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
              ∑ p : Fin n × Fin m, w.1 p *
                ((f (w.2 p) - f0 (w.2 p)) /
                  (integratedSquaredError Px f f0 + r))) :=
            Finset.measurable_sum _ (fun p _ => hterm p)
          exact (measurable_const.mul hsum).abs
        exact hsup4 G hne (fun f w => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, w.1 p *
          ((f (w.2 p) - f0 (w.2 p)) /
            (integratedSquaredError Px f f0 + r))|) hbase
      have hΨSmeas : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
          G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
            ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
              (integratedSquaredError Px f f0 + r))|)) := by
        have hbase : ∀ f ∈ G, Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
              ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                (integratedSquaredError Px f f0 + r))|) := by
          intro f hf
          have hterm : ∀ p : Fin n × Fin m, Measurable
              (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))) := by
            intro p
            have h1 : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => (z p).1.1) :=
              (measurable_fst.comp measurable_fst).comp (measurable_pi_apply p)
            have h2 : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => (z p).2.1) :=
              (measurable_fst.comp measurable_snd).comp (measurable_pi_apply p)
            have h3 : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                f ((z p).1.2)) :=
              (hfmeas f hf).comp
                ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply p))
            have h4 : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                f0 ((z p).1.2)) :=
              hf0meas.comp
                ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply p))
            exact (h1.sub h2).mul ((h3.sub h4).div_const _)
          have hsum : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
              ∑ p : Fin n × Fin m, ((z p).1.1 - (z p).2.1) *
                ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))) :=
            Finset.measurable_sum _ (fun p _ => hterm p)
          exact (measurable_const.mul hsum).abs
        have hsup5 : ∀ (S' : Finset (𝒳 → ℝ)) (hS : S'.Nonempty)
            (ψ : (𝒳 → ℝ) → (Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳)) → ℝ),
            (∀ f ∈ S', Measurable (ψ f)) → Measurable (fun z => S'.sup' hS (fun f => ψ f z)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
          | insert a s ha ih =>
              intro hS ψ hψ
              rcases s.eq_empty_or_nonempty with hs | hs
              · subst hs
                have hstep : (fun z => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f z))
                    = fun z => ψ a z := by
                  funext z
                  refine le_antisymm ?_ ?_
                  · rw [Finset.sup'_le_iff]
                    intro b hb
                    rw [Finset.mem_insert] at hb
                    rcases hb with rfl | hb
                    · exact le_rfl
                    · exact absurd hb (by simp)
                  · exact Finset.le_sup'_of_le (fun f => ψ f z) (Finset.mem_insert_self a ∅) le_rfl
                rw [hstep]
                exact hψ a (by simp)
              · have hstep : (fun z => (insert a s).sup' hS (fun f => ψ f z))
                    = fun z => ψ a z ⊔ s.sup' hs (fun f => ψ f z) := by
                  funext z
                  rw [Finset.sup'_insert hs]
                rw [hstep]
                have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
                have h2 : Measurable (fun z => s.sup' hs (fun f => ψ f z)) :=
                  ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
                exact h1.max h2
        exact hsup5 G hne (fun f z => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
          ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
            (integratedSquaredError Px f f0 + r))|) hbase
      have hΨσ : ∀ τ : Fin n × Fin m → Bool,
          Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * ((z p).1.1 - (z p).2.1) *
                ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|)) := by
        intro τ
        have hbase : ∀ f ∈ G, Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * ((z p).1.1 - (z p).2.1) *
                ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|) := by
          intro f hf
          have hterm : ∀ p : Fin n × Fin m, Measurable
              (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                repeatedMeasuresRademacherSign (τ p) * ((z p).1.1 - (z p).2.1) *
                  ((f ((z p).1.2) - f0 ((z p).1.2)) /
                    (integratedSquaredError Px f f0 + r))) := by
            intro p
            have h1 : Measurable
                (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => (z p).1.1) :=
              (measurable_fst.comp measurable_fst).comp (measurable_pi_apply p)
            have h2 : Measurable
                (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => (z p).2.1) :=
              (measurable_fst.comp measurable_snd).comp (measurable_pi_apply p)
            have h3 : Measurable
                (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => f ((z p).1.2)) :=
              (hfmeas f hf).comp
                ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply p))
            have h4 : Measurable
                (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) => f0 ((z p).1.2)) :=
              hf0meas.comp
                ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply p))
            exact (measurable_const.mul (h1.sub h2)).mul ((h3.sub h4).div_const _)
          have hsum : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))) :=
            Finset.measurable_sum _ (fun p _ => hterm p)
          exact (measurable_const.mul hsum).abs
        have hsup6 : ∀ (S' : Finset (𝒳 → ℝ)) (hS : S'.Nonempty)
            (ψ : (𝒳 → ℝ) → (Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳)) → ℝ),
            (∀ f ∈ S', Measurable (ψ f)) → Measurable (fun z => S'.sup' hS (fun f => ψ f z)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
          | insert a s ha ih =>
              intro hS ψ hψ
              rcases s.eq_empty_or_nonempty with hs | hs
              · subst hs
                have hstep : (fun z => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f z))
                    = fun z => ψ a z := by
                  funext z
                  refine le_antisymm ?_ ?_
                  · rw [Finset.sup'_le_iff]
                    intro b hb
                    rw [Finset.mem_insert] at hb
                    rcases hb with rfl | hb
                    · exact le_rfl
                    · exact absurd hb (by simp)
                  · exact Finset.le_sup'_of_le (fun f => ψ f z) (Finset.mem_insert_self a ∅) le_rfl
                rw [hstep]
                exact hψ a (by simp)
              · have hstep : (fun z => (insert a s).sup' hS (fun f => ψ f z))
                    = fun z => ψ a z ⊔ s.sup' hs (fun f => ψ f z) := by
                  funext z
                  rw [Finset.sup'_insert hs]
                rw [hstep]
                have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
                have h2 : Measurable (fun z => s.sup' hs (fun f => ψ f z)) :=
                  ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
                exact h1.max h2
        exact hsup6 G hne (fun f z => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
          repeatedMeasuresRademacherSign (τ p) * ((z p).1.1 - (z p).2.1) *
            ((f ((z p).1.2) - f0 ((z p).1.2)) /
              (integratedSquaredError Px f f0 + r))|) hbase
      have hΦnn : ∀ (v : Fin n × Fin m → ℝ) (y : Fin n × Fin m → 𝒳), 0 ≤
          G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, v p *
            ((f (y p) - f0 (y p)) /
              (integratedSquaredError Px f f0 + r))|) := by
        intro v y
        obtain ⟨f₀, hf₀⟩ := hne
        exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le
          (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, v p *
            ((f (y p) - f0 (y p)) /
              (integratedSquaredError Px f f0 + r))|) hf₀ le_rfl)
      have hDmeas : Measurable (fun q : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
          ((fun p : Fin n × Fin m => (q p).1.1 - (q p).2.1),
            (fun p : Fin n × Fin m => (q p).1.2))) := by
        refine Measurable.prodMk ?_ ?_
        · refine measurable_pi_iff.2 (fun p => ?_)
          exact ((measurable_fst.comp measurable_fst).comp (measurable_pi_apply p)).sub
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply p))
        · refine measurable_pi_iff.2 (fun p => ?_)
          exact (measurable_snd.comp measurable_fst).comp (measurable_pi_apply p)
      have hDsmeas : ∀ τ : Fin n × Fin m → Bool,
          Measurable (fun q : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            ((fun p : Fin n × Fin m =>
                repeatedMeasuresRademacherSign (τ p) * ((q p).1.1 - (q p).2.1)),
              (fun p : Fin n × Fin m => (q p).1.2))) := by
        intro τ
        refine Measurable.prodMk ?_ ?_
        · refine measurable_pi_iff.2 (fun p => ?_)
          exact measurable_const.mul
            (((measurable_fst.comp measurable_fst).comp (measurable_pi_apply p)).sub
              ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply p)))
        · refine measurable_pi_iff.2 (fun p => ?_)
          exact (measurable_snd.comp measurable_fst).comp (measurable_pi_apply p)
      have hproba : ∀ p : Fin n × Fin m,
          IsProbabilityMeasure (μ.map (fun ω => a ω p.1 p.2)) := by
        intro p
        refine ⟨?_⟩
        rw [MeasureTheory.Measure.map_apply (hameas p) MeasurableSet.univ]
        simp [hμ.measure_univ]
      have hprobX : ∀ p : Fin n × Fin m,
          IsProbabilityMeasure (μ.map (fun ω => X ω p.1 p.2)) := by
        intro p
        refine ⟨?_⟩
        rw [MeasureTheory.Measure.map_apply (hXmeas p) MeasurableSet.univ]
        simp [hμ.measure_univ]
      have hΨTnn : ∀ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳), 0 ≤
          ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|) := by
        intro z
        refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun τ _ => ?_))
        exact hΦnn (fun p => repeatedMeasuresRademacherSign (τ p) *
          ((z p).1.1 - (z p).2.1)) (fun p => (z p).1.2)
      have hstep1 : ∫ ω, L ω ∂μ ≤ ∫ ω, (∫ ω', S ω ω' ∂μ) ∂μ := by
        refine integral_mono_ae hLint hInt1 ?_
        filter_upwards with ω
        exact hghost ω
      have hfubS : ∫ ω, (∫ ω', S ω ω' ∂μ) ∂μ = ∫ q : Ωp × Ωp, S q.1 q.2 ∂(μ.prod μ) :=
        (MeasureTheory.integral_prod (fun q : Ωp × Ωp => S q.1 q.2) hJ).symm
      have hStr : ∫ q : Ωp × Ωp, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
              ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                (integratedSquaredError Px f f0 + r))|) ∂(μ.prod μ)
          = ∫ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
              G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
                ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|)
              ∂(Measure.pi (fun p : Fin n × Fin m =>
                (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))).prod
                  (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))))) := by
        haveI := hμ
        have hF : ∀ p : Fin n × Fin m, Measurable (fun ω => (a ω p.1 p.2, X ω p.1 p.2)) :=
          fun p => (hameas p).prodMk (hXmeas p)
        have hnode1 := statopia_math_node_1888739706_99755842 (μ := μ) (ι := Fin n × Fin m)
          (β := fun _ : Fin n × Fin m => ℝ × 𝒳)
          (F := fun p ω => (a ω p.1 p.2, X ω p.1 p.2)) hF hpairindep
        refine hnode1.2.1 (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
              ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                (integratedSquaredError Px f f0 + r))|)) hΨSmeas (Or.inl ?_)
        intro z
        obtain ⟨f₀, hf₀⟩ := hne
        exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le
          (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
            ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
              (integratedSquaredError Px f f0 + r))|) hf₀ le_rfl)
      have hTstr : ∫ q : Ωp × Ωp, ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                  ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|) ∂(μ.prod μ)
          = ∫ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
              ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
                ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                    ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                      (integratedSquaredError Px f f0 + r))|)
              ∂(Measure.pi (fun p : Fin n × Fin m =>
                (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))).prod
                  (μ.map (fun ω => (a ω p.1 p.2, X ω p.1 p.2))))) := by
        haveI := hμ
        have hF : ∀ p : Fin n × Fin m, Measurable (fun ω => (a ω p.1 p.2, X ω p.1 p.2)) :=
          fun p => (hameas p).prodMk (hXmeas p)
        have hnode1 := statopia_math_node_1888739706_99755842 (μ := μ) (ι := Fin n × Fin m)
          (β := fun _ : Fin n × Fin m => ℝ × 𝒳)
          (F := fun p ω => (a ω p.1 p.2, X ω p.1 p.2)) hF hpairindep
        refine hnode1.2.1 (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                  ((z p).1.1 - (z p).2.1) * ((f ((z p).1.2) - f0 ((z p).1.2)) /
                    (integratedSquaredError Px f f0 + r))|))
          (measurable_const.mul (Finset.measurable_sum _ (fun τ _ => hΨσ τ))) (Or.inl ?_)
        intro z
        refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun τ _ => ?_))
        obtain ⟨f₀, hf₀⟩ := hne
        exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le
          (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (τ p) * ((z p).1.1 - (z p).2.1) *
              ((f ((z p).1.2) - f0 ((z p).1.2)) /
                (integratedSquaredError Px f f0 + r))|) hf₀ le_rfl)
      have hTell : ∀ (ω ω' : Ωp),
          ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ τ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
                (a ω p.1 p.2 - a ω' p.1 p.2) *
                  ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|)
          = T ω ω' := by
        intro ω ω'
        rw [hTprod ω ω']
        have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
        have hstep : ∀ τ : Fin n × Fin m → Bool,
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * (a ω p.1 p.2 - a ω' p.1 p.2) *
                ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|)
            = ((n : ℝ) * (m : ℝ))⁻¹ * G.sup' hne (fun f => |∑ p : Fin n × Fin m,
              repeatedMeasuresRademacherSign (τ p) * (a ω p.1 p.2 - a ω' p.1 p.2) *
                ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|) := by
          intro τ
          have h0 := hsup'_mul ((n : ℝ) * (m : ℝ))⁻¹ hM
            (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p) *
              (a ω p.1 p.2 - a ω' p.1 p.2) * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px f f0 + r))|)
          rw [← h0]
          exact Finset.sup'_congr hne rfl (fun f _ => by rw [abs_mul, abs_of_pos hM])
        rw [Finset.sum_congr rfl (fun τ _ => hstep τ), ← Finset.mul_sum]
        ring
      have hnode2 := statopia_math_node_1980288874_66bbae27 (ι := Fin n × Fin m) 𝒳
        (fun p => μ.map (fun ω => a ω p.1 p.2)) (fun p => μ.map (fun ω => X ω p.1 p.2))
        hproba hprobX
      have hpush := hnode2.1
      let ρ : Measure (Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳)) :=
        Measure.pi (fun p : Fin n × Fin m =>
          ((μ.map (fun ω => a ω p.1 p.2)).prod (μ.map (fun ω => X ω p.1 p.2))).prod
            ((μ.map (fun ω => a ω p.1 p.2)).prod (μ.map (fun ω => X ω p.1 p.2))))
      have hconcD := hnode2.2.2.2.1
      let Φf : (Fin n × Fin m → ℝ) → (Fin n × Fin m → 𝒳) → ℝ :=
        fun v y => G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, v p *
          ((f (y p) - f0 (y p)) / (integratedSquaredError Px f f0 + r))|)
      have hΦfm : Measurable (Function.uncurry Φf) := hΦmeas
      have hΦfnn : ∀ (v : Fin n × Fin m → ℝ) (y : Fin n × Fin m → 𝒳), 0 ≤ Φf v y := hΦnn
      have hΦfe : Measurable (fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
          ENNReal.ofReal (Φf w.1 w.2)) := hΦfm.ennreal_ofReal
      have hper : ∀ σ : Fin n × Fin m → Bool,
          (∫⁻ q, ENNReal.ofReal (Φf (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2)) ∂ρ)
            = ∫⁻ q, ENNReal.ofReal
                (Φf (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                  (fun p => (q p).1.2)) ∂ρ := by
        intro σ
        calc (∫⁻ q, ENNReal.ofReal
                (Φf (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2)) ∂ρ)
            = ∫⁻ w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳), ENNReal.ofReal (Φf w.1 w.2)
                ∂(ρ.map (fun q => ((fun p : Fin n × Fin m => (q p).1.1 - (q p).2.1),
                  (fun p : Fin n × Fin m => (q p).1.2)))) := by
                rw [MeasureTheory.lintegral_map
                  (g := fun q : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                    ((fun p : Fin n × Fin m => (q p).1.1 - (q p).2.1),
                      (fun p : Fin n × Fin m => (q p).1.2)))
                  (f := fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
                    ENNReal.ofReal (Φf w.1 w.2)) hΦfe hDmeas]
          _ = ∫⁻ w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳), ENNReal.ofReal (Φf w.1 w.2)
                ∂(ρ.map (fun q => ((fun p : Fin n × Fin m =>
                    (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1)),
                  (fun p : Fin n × Fin m => (q p).1.2)))) := by
                rw [hpush σ]
          _ = ∫⁻ q, ENNReal.ofReal
                (Φf (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                  (fun p => (q p).1.2)) ∂ρ := by
                rw [MeasureTheory.lintegral_map
                  (g := fun q : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
                    ((fun p : Fin n × Fin m =>
                        (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1)),
                      (fun p : Fin n × Fin m => (q p).1.2)))
                  (f := fun w : (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) =>
                    ENNReal.ofReal (Φf w.1 w.2)) hΦfe (hDsmeas σ)]
      have hofRealT : ∀ q : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
          ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                ((q p).1.1 - (q p).2.1) * ((f ((q p).1.2) - f0 ((q p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|))
          = ((Fintype.card (Fin n × Fin m → Bool) : ℝ≥0∞))⁻¹ *
            ∑ σ : Fin n × Fin m → Bool, ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                ((q p).1.1 - (q p).2.1) * ((f ((q p).1.2) - f0 ((q p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|)) := by
        intro q
        have hcardpos : (0 : ℝ) < (Fintype.card (Fin n × Fin m → Bool) : ℝ) := by
          have hc0 : 0 < Fintype.card (Fin n × Fin m → Bool) :=
            Fintype.card_pos_iff.2 ⟨fun _ => true⟩
          exact_mod_cast hc0
        rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.2 hcardpos))]
        congr 1
        · rw [ENNReal.ofReal_inv_of_pos hcardpos, ENNReal.ofReal_natCast]
        · exact ENNReal.ofReal_sum_of_nonneg (fun σ _ => hΦnn _ _)
      have hstep2enn : ∫⁻ q : Ωp × Ωp, ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
              ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                (integratedSquaredError Px f f0 + r))|)) ∂(μ.prod μ)
          = ∫⁻ q : Ωp × Ωp, ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                  ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|)) ∂(μ.prod μ) := by
        have hZmeas : Measurable (fun q : Ωp × Ωp => fun p : Fin n × Fin m =>
            ((a q.1 p.1 p.2, X q.1 p.1 p.2), (a q.2 p.1 p.2, X q.2 p.1 p.2))) := by
          refine measurable_pi_iff.2 (fun p => ?_)
          exact (((hameas p).comp measurable_fst).prodMk ((hXmeas p).comp measurable_fst)).prodMk
            (((hameas p).comp measurable_snd).prodMk ((hXmeas p).comp measurable_snd))
        have hZmap : (μ.prod μ).map (fun q : Ωp × Ωp => fun p : Fin n × Fin m =>
            ((a q.1 p.1 p.2, X q.1 p.1 p.2), (a q.2 p.1 p.2, X q.2 p.1 p.2))) = ρ := by
          haveI := hμ
          have hnode1b := statopia_math_node_1888739706_99755842 (μ := μ) (ι := Fin n × Fin m)
            (β := fun _ : Fin n × Fin m => ℝ × 𝒳)
            (F := fun p ω => (a ω p.1 p.2, X ω p.1 p.2))
            (fun p => (hameas p).prodMk (hXmeas p)) hpairindep
          exact hnode1b.1.trans hρeq
        have hDm : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, ((z p).1.1 - (z p).2.1) *
                ((f ((z p).1.2) - f0 ((z p).1.2)) /
                  (integratedSquaredError Px f f0 + r))|))) :=
          hΨSmeas.ennreal_ofReal
        have hAm : Measurable (fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                  ((z p).1.1 - (z p).2.1) *
                    ((f ((z p).1.2) - f0 ((z p).1.2)) /
                      (integratedSquaredError Px f f0 + r))|))) :=
          (measurable_const.mul (Finset.measurable_sum _ (fun σ _ => hΨσ σ))).ennreal_ofReal
        have hL1 : ∫⁻ q : Ωp × Ωp, ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|)) ∂(μ.prod μ)
            = ∫⁻ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
                ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ p : Fin n × Fin m, ((z p).1.1 - (z p).2.1) *
                    ((f ((z p).1.2) - f0 ((z p).1.2)) /
                      (integratedSquaredError Px f f0 + r))|)) ∂ρ := by
          have hmap := MeasureTheory.lintegral_map (μ := μ.prod μ)
            (g := fun q : Ωp × Ωp => fun p : Fin n × Fin m =>
              ((a q.1 p.1 p.2, X q.1 p.1 p.2), (a q.2 p.1 p.2, X q.2 p.1 p.2)))
            (f := fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
              ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, ((z p).1.1 - (z p).2.1) *
                  ((f ((z p).1.2) - f0 ((z p).1.2)) /
                    (integratedSquaredError Px f f0 + r))|)))
            hDm hZmeas
          rw [hZmap] at hmap
          exact (MeasureTheory.lintegral_congr (fun q => rfl)).trans hmap.symm
        have hL2 : ∫⁻ q : Ωp × Ωp, ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                  (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                    ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                      (integratedSquaredError Px f f0 + r))|)) ∂(μ.prod μ)
            = ∫⁻ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
                ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
                  ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                      ((z p).1.1 - (z p).2.1) *
                        ((f ((z p).1.2) - f0 ((z p).1.2)) /
                          (integratedSquaredError Px f f0 + r))|)) ∂ρ := by
          have hmap := MeasureTheory.lintegral_map (μ := μ.prod μ)
            (g := fun q : Ωp × Ωp => fun p : Fin n × Fin m =>
              ((a q.1 p.1 p.2, X q.1 p.1 p.2), (a q.2 p.1 p.2, X q.2 p.1 p.2)))
            (f := fun z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳) =>
              ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
                ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                    ((z p).1.1 - (z p).2.1) *
                      ((f ((z p).1.2) - f0 ((z p).1.2)) /
                        (integratedSquaredError Px f f0 + r))|)))
            hAm hZmeas
          rw [hZmap] at hmap
          exact (MeasureTheory.lintegral_congr (fun q => rfl)).trans hmap.symm
        have hLρ : (∫⁻ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
              ENNReal.ofReal (G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, ((z p).1.1 - (z p).2.1) *
                  ((f ((z p).1.2) - f0 ((z p).1.2)) /
                    (integratedSquaredError Px f f0 + r))|)) ∂ρ)
            = ∫⁻ z : Fin n × Fin m → (ℝ × 𝒳) × (ℝ × 𝒳),
                ENNReal.ofReal (((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
                  ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                      ((z p).1.1 - (z p).2.1) *
                        ((f ((z p).1.2) - f0 ((z p).1.2)) /
                          (integratedSquaredError Px f f0 + r))|)) ∂ρ := by
          have hconc := hconcD (fun (v : Fin n × Fin m → ℝ) (y : Fin n × Fin m → 𝒳) =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m, v p *
              ((f (y p) - f0 (y p)) /
                (integratedSquaredError Px f f0 + r))|)) hΦmeas hΦnn
          refine hconc.trans ?_
          refine MeasureTheory.lintegral_congr (fun z => ?_)
          rw [hofRealT z]
          simp only [repeatedMeasuresRademacherSign]
        exact hL1.trans (hLρ.trans hL2.symm)
      have hTle : ∀ (ω ω' : Ωp), (∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta) →
          (∀ p : Fin n × Fin m, |a ω' p.1 p.2| ≤ 2 * beta) → T ω ω' ≤ 4 * beta * R ω := by
        intro ω ω' hb hb'
        have hMpos : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := le_of_lt (inv_pos.2 hnmpos)
        have hK : 0 ≤ 4 * beta := by linarith
        have hc : ∀ p : Fin n × Fin m, |a ω p.1 p.2 - a ω' p.1 p.2| ≤ 4 * beta := by
          intro p
          have h3 : |a ω p.1 p.2 - a ω' p.1 p.2| ≤ |a ω p.1 p.2| + |a ω' p.1 p.2| := by
            simpa [sub_eq_add_neg] using abs_add_le (a ω p.1 p.2) (-(a ω' p.1 p.2))
          linarith [hb p, hb' p]
        have hchild := statopia_math_node_223169480_64077207 (ι := Fin n × Fin m)
          (F := 𝒳 → ℝ) G hne
          (fun f p => (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r))
          (fun p => a ω p.1 p.2 - a ω' p.1 p.2) (4 * beta) hK hc
        have hle := mul_le_mul_of_nonneg_left hchild hMpos
        rw [hTprod ω ω', hRprod ω]
        exact le_trans hle (le_of_eq (by ring))
      have hJ2 : Integrable (fun q : Ωp × Ωp => T q.1 q.2) (μ.prod μ) := by
        have hsupmeas3 : ∀ (S' : Finset (𝒳 → ℝ)) (hS : S'.Nonempty)
            (ψ : (𝒳 → ℝ) → Ωp × Ωp → ℝ),
            (∀ f ∈ S', Measurable (ψ f)) → Measurable (fun q => S'.sup' hS (fun f => ψ f q)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => intro hS; exact absurd hS (Finset.not_nonempty_empty)
          | insert a s ha ih =>
              intro hS ψ hψ
              rcases s.eq_empty_or_nonempty with hs | hs
              · subst hs
                have hstep : (fun q => (insert a (∅ : Finset (𝒳 → ℝ))).sup' hS (fun f => ψ f q))
                    = fun q => ψ a q := by
                  funext q
                  refine le_antisymm ?_ ?_
                  · rw [Finset.sup'_le_iff]
                    intro b hb
                    rw [Finset.mem_insert] at hb
                    rcases hb with rfl | hb
                    · exact le_rfl
                    · exact absurd hb (by simp)
                  · exact Finset.le_sup'_of_le (fun f => ψ f q) (Finset.mem_insert_self a ∅) le_rfl
                rw [hstep]
                exact hψ a (by simp)
              · have hstep : (fun q => (insert a s).sup' hS (fun f => ψ f q))
                    = fun q => ψ a q ⊔ s.sup' hs (fun f => ψ f q) := by
                  funext q
                  rw [Finset.sup'_insert hs]
                rw [hstep]
                have h1 : Measurable (ψ a) := hψ a (Finset.mem_insert_self a s)
                have h2 : Measurable (fun q => s.sup' hs (fun f => ψ f q)) :=
                  ih hs ψ (fun f hf => hψ f (Finset.mem_insert_of_mem hf))
                exact h1.max h2
        have hbase : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), f ∈ G → ∀ (i : Fin n) (j : Fin m),
            Measurable (fun q : Ωp × Ωp => repeatedMeasuresRademacherSign (σ i j) *
              (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))) := by
          intro σ f hf i j
          have h1 : Measurable (fun q : Ωp × Ωp => a q.1 i j) :=
            (hameas (i, j)).comp measurable_fst
          have h2 : Measurable (fun q : Ωp × Ωp => a q.2 i j) :=
            (hameas (i, j)).comp measurable_snd
          have h3 : Measurable (fun q : Ωp × Ωp => (f (X q.1 i j) - f0 (X q.1 i j)) /
              (integratedSquaredError Px f f0 + r)) :=
            ((((hfmeas f hf).comp (hXmeas (i, j))).comp measurable_fst).sub
              ((hf0meas.comp (hXmeas (i, j))).comp measurable_fst)).div_const _
          exact (measurable_const.mul (h1.sub h2)).mul h3
        have hinnerSup : ∀ σ : Fin n → Fin m → Bool, Measurable (fun q : Ωp × Ωp =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|)) := by
          intro σ
          refine hsupmeas3 G hne (fun f q => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
              ((f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r))|) (fun f hf => ?_)
          have hsum : Measurable (fun q : Ωp × Ωp => ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))) := by
            refine Finset.measurable_sum _ (fun i _ => ?_)
            exact Finset.measurable_sum _ (fun j _ => hbase σ f hf i j)
          exact (measurable_const.mul hsum).abs
        have hinT : Measurable (fun q : Ωp × Ωp => T q.1 q.2) := by
          have hsum2 := Finset.measurable_sum (Finset.univ : Finset (Fin n → Fin m → Bool))
            (fun σ _ => hinnerSup σ)
          exact measurable_const.mul hsum2
        have hae1 : ∀ᵐ q : Ωp × Ωp ∂(μ.prod μ), ∀ p : Fin n × Fin m, |a q.1 p.1 p.2| ≤ 2 * beta := by
          rw [MeasureTheory.ae_iff]
          have hset : {q : Ωp × Ωp | ¬ ∀ p : Fin n × Fin m, |a q.1 p.1 p.2| ≤ 2 * beta}
              = {ω : Ωp | ¬ ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta} ×ˢ (Set.univ : Set Ωp) := by
            ext q
            simp
          rw [hset, MeasureTheory.Measure.prod_prod, MeasureTheory.ae_iff.1 hbddall, zero_mul]
        have hae2 : ∀ᵐ q : Ωp × Ωp ∂(μ.prod μ), ∀ p : Fin n × Fin m, |a q.2 p.1 p.2| ≤ 2 * beta := by
          rw [MeasureTheory.ae_iff]
          have hset : {q : Ωp × Ωp | ¬ ∀ p : Fin n × Fin m, |a q.2 p.1 p.2| ≤ 2 * beta}
              = (Set.univ : Set Ωp) ×ˢ {ω : Ωp | ¬ ∀ p : Fin n × Fin m, |a ω p.1 p.2| ≤ 2 * beta} := by
            ext q
            simp
          rw [hset, MeasureTheory.Measure.prod_prod, MeasureTheory.ae_iff.1 hbddall, mul_zero]
        have hCpos : 0 < ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ := by
          refine inv_pos.2 ?_
          exact_mod_cast Fintype.card_pos
        refine Integrable.of_bound hinT.aestronglyMeasurable
          (((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ _σ : Fin n → Fin m → Bool,
            ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r)) ?_
        filter_upwards [hae1, hae2] with q h1 h2
        have hsupLe : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), f ∈ G →
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) / (integratedSquaredError Px f f0 + r))|
              ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r) := by
          intro σ f hf
          have hterms : ∀ (i : Fin n) (j : Fin m),
              |repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))| ≤ (4 * beta) * (2 * b1 / r) := by
            intro i j
            have hsign : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
              by_cases hb : σ i j
              · simp [repeatedMeasuresRademacherSign, hb]
              · simp [repeatedMeasuresRademacherSign, hb]
            have hc : |a q.1 i j - a q.2 i j| ≤ 4 * beta := by
              have h3 : |a q.1 i j - a q.2 i j| ≤ |a q.1 i j| + |a q.2 i j| := by
                simpa [sub_eq_add_neg] using abs_add_le (a q.1 i j) (-(a q.2 i j))
              linarith [h1 (i, j), h2 (i, j)]
            have hu : |(f (X q.1 i j) - f0 (X q.1 i j)) /
                (integratedSquaredError Px f f0 + r)| ≤ 2 * b1 / r := hubound f hf q.1 (i, j)
            calc |repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                  ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))|
                = |repeatedMeasuresRademacherSign (σ i j)| * |a q.1 i j - a q.2 i j| *
                    |(f (X q.1 i j) - f0 (X q.1 i j)) /
                      (integratedSquaredError Px f f0 + r)| := by rw [abs_mul, abs_mul]
              _ = 1 * (|a q.1 i j - a q.2 i j| *
                    |(f (X q.1 i j) - f0 (X q.1 i j)) /
                      (integratedSquaredError Px f f0 + r)|) := by rw [hsign]; ring
              _ ≤ 1 * ((4 * beta) * (2 * b1 / r)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul hc hu (abs_nonneg _) (by linarith))
                    zero_le_one
              _ = (4 * beta) * (2 * b1 / r) := one_mul _
          calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                  ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))|
              = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                  ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))| := by
                  rw [abs_mul, abs_of_pos (inv_pos.2 hnmpos)]
            _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                |repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                  ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))| := by
                refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.2 hnmpos))
                calc |∑ i : Fin n, ∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                        ((f (X q.1 i j) - f0 (X q.1 i j)) /
                          (integratedSquaredError Px f f0 + r))|
                    ≤ ∑ i : Fin n, |∑ j : Fin m,
                        repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                          ((f (X q.1 i j) - f0 (X q.1 i j)) /
                            (integratedSquaredError Px f f0 + r))| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                        |repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                          ((f (X q.1 i j) - f0 (X q.1 i j)) /
                            (integratedSquaredError Px f f0 + r))| :=
                      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
                  Finset.sum_le_sum (fun j _ => hterms i j))) (le_of_lt (inv_pos.2 hnmpos))
        have hsupAbs : ∀ σ : Fin n → Fin m → Bool,
            |G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|)|
              ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r) := by
          intro σ
          have hnn : 0 ≤ G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (a q.1 i j - a q.2 i j) *
                ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|) := by
            obtain ⟨f₀, hf₀⟩ := hne
            exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le _ hf₀ le_rfl)
          rw [abs_of_nonneg hnn]
          exact (Finset.sup'_le_iff hne _).2 (fun f hf => hsupLe σ f hf)
        have hTdef : T q.1 q.2 = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
                (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|) := rfl
        rw [hTdef, Real.norm_eq_abs, abs_mul, abs_of_pos hCpos]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCpos)
        calc |∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
                (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                  (integratedSquaredError Px f f0 + r))|)|
            ≤ ∑ σ : Fin n → Fin m → Bool, |G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
                  (a q.1 i j - a q.2 i j) * ((f (X q.1 i j) - f0 (X q.1 i j)) /
                    (integratedSquaredError Px f f0 + r))|)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Fin n → Fin m → Bool,
              ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (4 * beta) * (2 * b1 / r) :=
              Finset.sum_le_sum (fun σ _ => hsupAbs σ)
      have hIntT : Integrable (fun ω => ∫ ω', T ω ω' ∂μ) μ :=
        MeasureTheory.Integrable.integral_prod_left hJ2
      have hfubT : ∫ ω, (∫ ω', T ω ω' ∂μ) ∂μ = ∫ q : Ωp × Ωp, T q.1 q.2 ∂(μ.prod μ) :=
        (MeasureTheory.integral_prod (fun q : Ωp × Ωp => T q.1 q.2) hJ2).symm
      have hstep2 : ∫ ω, (∫ ω', S ω ω' ∂μ) ∂μ ≤ ∫ ω, (∫ ω', T ω ω' ∂μ) ∂μ := by
        rw [hfubS, hfubT]
        have hTpt2 : ∀ (ω ω' : Ωp), T ω ω' = ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                (a ω p.1 p.2 - a ω' p.1 p.2) *
                  ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                    (integratedSquaredError Px f f0 + r))|) := fun ω ω' => (hTell ω ω').symm
        have hIntS : Integrable (fun q : Ωp × Ωp => G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|)) (μ.prod μ) := by
          simpa only [hSprod] using hJ
        have hIntT : Integrable (fun q : Ωp × Ωp => ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                  (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                    ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                      (integratedSquaredError Px f f0 + r))|)) (μ.prod μ) := by
          simpa only [hTpt2] using hJ2
        have hS : (∫ q : Ωp × Ωp, S q.1 q.2 ∂(μ.prod μ))
            = ∫ q : Ωp × Ωp, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|) ∂(μ.prod μ) := by
          simp only [hSprod]
        have hT : (∫ q : Ωp × Ωp, T q.1 q.2 ∂(μ.prod μ))
            = ∫ q : Ωp × Ωp, ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                  (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                    ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                      (integratedSquaredError Px f f0 + r))|) ∂(μ.prod μ) := by
          simp only [hTpt2]
        rw [hS, hT]
        refine le_of_eq ?_
        have hSnnae : 0 ≤ᶠ[ae (μ.prod μ)] (fun q : Ωp × Ωp =>
            G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ p : Fin n × Fin m, (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r))|)) :=
          Filter.Eventually.of_forall (fun q =>
            hΦnn (fun p => a q.1 p.1 p.2 - a q.2 p.1 p.2) (fun p => X q.1 p.1 p.2))
        have hTnnae : 0 ≤ᶠ[ae (μ.prod μ)] (fun q : Ωp × Ωp =>
            ((Fintype.card (Fin n × Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n × Fin m → Bool, G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
                  (a q.1 p.1 p.2 - a q.2 p.1 p.2) *
                    ((f (X q.1 p.1 p.2) - f0 (X q.1 p.1 p.2)) /
                      (integratedSquaredError Px f f0 + r))|)) :=
          Filter.Eventually.of_forall (fun q => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
            (Finset.sum_nonneg (fun σ _ => hΦnn
              (fun p => repeatedMeasuresRademacherSign (σ p) * (a q.1 p.1 p.2 - a q.2 p.1 p.2))
              (fun p => X q.1 p.1 p.2))))
        rw [Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.integral_eq_lintegral_toReal_of_nonneg
            hSnnae hIntS,
          Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.integral_eq_lintegral_toReal_of_nonneg
            hTnnae hIntT, hstep2enn]
      have hstep3 : ∫ ω, (∫ ω', T ω ω' ∂μ) ∂μ ≤ ∫ ω, (∫ ω', 4 * beta * R ω ∂μ) ∂μ := by
        have hvalR : (fun ω : Ωp => ∫ _ω', 4 * beta * R ω ∂μ) = fun ω => 4 * beta * R ω := by
          funext ω
          have huniv : μ.real (Set.univ : Set Ωp) = 1 := by
            rw [Measure.real, hμ.measure_univ]
            simp
          rw [integral_const, huniv, one_smul]
        have hIntR : Integrable (fun ω : Ωp => ∫ _ω', 4 * beta * R ω ∂μ) μ := by
          rw [hvalR]
          exact hRint.const_mul (4 * beta)
        refine integral_mono_ae hIntT hIntR ?_
        filter_upwards [hbddall] with ω hω
        have hA : Integrable (fun ω' : Ωp => T ω ω') μ := by
          have hKnn : 0 ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
            refine mul_nonneg (le_of_lt (inv_pos.2 hnmpos))
              (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_)))
            exact mul_nonneg (by positivity) (div_nonneg (by linarith) (le_of_lt hr))
          have hbase : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ) (i : Fin n) (j : Fin m),
              Measurable (fun ω' : Ωp =>
                repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                  ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))) := by
            intro σ f i j
            exact (measurable_const.mul (measurable_const.sub (hameas (i, j)))).mul_const _
          have hinner : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), Measurable (fun ω' : Ωp =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                  ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))|) := by
            intro σ f
            have hsum := Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
              Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => hbase σ f i j))
            exact (measurable_const.mul hsum).abs
          have hmeasA : Measurable (fun ω' : Ωp => T ω ω') := by
            have hsup : ∀ σ : Fin n → Fin m → Bool, Measurable (fun ω' : Ωp =>
                G.sup' hne (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))|)) := by
              intro σ
              exact hsupmeas G hne (fun f ω' => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|)
                (fun f hf => hinner σ f)
            have hsum2 := Finset.measurable_sum (Finset.univ : Finset (Fin n → Fin m → Bool))
              (fun σ _ => hsup σ)
            exact measurable_const.mul hsum2
          refine Integrable.of_bound hmeasA.aestronglyMeasurable
            (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (|a ω i j| + 2 * beta) * (2 * b1 / r)) ?_
          filter_upwards [hbddall] with ω' hω'
          have hpt : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ), f ∈ G →
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                  ((f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r))|
                ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
            intro σ f hf
            have h1 : |∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|
                ≤ ∑ i : Fin n, ∑ j : Fin m,
                    |repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))| := by
              calc |∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))|
                  ≤ ∑ i : Fin n, |∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                        ((f (X ω i j) - f0 (X ω i j)) /
                          (integratedSquaredError Px f f0 + r))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                      |repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                        ((f (X ω i j) - f0 (X ω i j)) /
                          (integratedSquaredError Px f f0 + r))| :=
                    Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
            have h2 : ∑ i : Fin n, ∑ j : Fin m,
                  |repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|
                ≤ ∑ i : Fin n, ∑ j : Fin m, (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
              rw [abs_mul, abs_mul]
              have hsign : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
                simp only [repeatedMeasuresRademacherSign]
                split <;> simp
              rw [hsign, one_mul]
              refine mul_le_mul ?_ (hubound f hf ω (i, j)) (abs_nonneg _) (by positivity)
              calc |a ω i j - a ω' i j| ≤ |a ω i j| + |a ω' i j| := by
                    have hh := abs_add_le (a ω i j) (-(a ω' i j))
                    rwa [abs_neg, ← sub_eq_add_neg] at hh
                _ ≤ |a ω i j| + 2 * beta := by linarith [hω' (i, j)]
            have hM : 0 < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.2 hnmpos
            rw [abs_mul, abs_of_pos hM]
            exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hM)
          have hle : T ω ω' ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
            have hsup : ∀ σ : Fin n → Fin m → Bool, G.sup' hne (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|)
                ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    (|a ω i j| + 2 * beta) * (2 * b1 / r) := by
              intro σ
              rw [Finset.sup'_le_iff]
              exact hpt σ
            have hsum_le : ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                      ((f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r))|)
                ≤ ∑ _σ : Fin n → Fin m → Bool, ((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ i : Fin n, ∑ j : Fin m, (|a ω i j| + 2 * beta) * (2 * b1 / r) :=
              Finset.sum_le_sum (fun σ _ => hsup σ)
            have hsumval : ∑ _σ : Fin n → Fin m → Bool, ((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m, (|a ω i j| + 2 * beta) * (2 * b1 / r)
                = (Fintype.card (Fin n → Fin m → Bool) : ℝ) *
                  (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    (|a ω i j| + 2 * beta) * (2 * b1 / r)) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcardpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
              have hc0 : 0 < Fintype.card (Fin n → Fin m → Bool) :=
                Fintype.card_pos_iff.2 ⟨fun _ _ => true⟩
              exact_mod_cast hc0
            refine le_trans (mul_le_mul_of_nonneg_left (le_trans hsum_le (le_of_eq hsumval))
              (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcardpos), one_mul]
          have hnn : 0 ≤ T ω ω' := by
            show 0 ≤ ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, G.sup' hne (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (a ω i j - a ω' i j) *
                    ((f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r))|)
            refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
              (Finset.sum_nonneg (fun σ _ => ?_))
            obtain ⟨g, hg⟩ := hne
            exact Finset.le_sup'_of_le _ hg (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hle
        refine integral_mono_ae hA (integrable_const (4 * beta * R ω)) ?_
        filter_upwards [hbddall] with ω' hω'
        exact hTle ω ω' hω hω'
      have hstep4 : ∫ ω, (∫ ω', 4 * beta * R ω ∂μ) ∂μ = 4 * beta * ∫ ω, R ω ∂μ := by
        have hinner : ∀ ω : Ωp, (∫ _ω' : Ωp, 4 * beta * R ω ∂μ) = 4 * beta * R ω := by
          intro ω
          have huniv : μ.real (Set.univ : Set Ωp) = 1 := by
            rw [Measure.real, hμ.measure_univ]
            simp
          rw [integral_const, huniv, one_smul]
        simp only [hinner]
        rw [integral_const_mul]
      calc ∫ ω, L ω ∂μ ≤ ∫ ω, (∫ ω', S ω ω' ∂μ) ∂μ := hstep1
        _ ≤ ∫ ω, (∫ ω', T ω ω' ∂μ) ∂μ := hstep2
        _ ≤ ∫ ω, (∫ ω', 4 * beta * R ω ∂μ) ∂μ := hstep3
        _ = 4 * beta * ∫ ω, R ω ∂μ := hstep4
    · have hL0 : L = fun _ => (0 : ℝ) := by
        funext ω
        show (if h : G.Nonempty then G.sup' h (A ω) else 0) = 0
        rw [dif_neg hne]
      have hR0 : R = fun _ => (0 : ℝ) := by
        funext ω
        show (if h : G.Nonempty then ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool, G.sup' h (B ω σ) else 0) = 0
        rw [dif_neg hne]
      rw [hL0, hR0]
      simp
  exact hsymm
  /- @proof-region region.target-node.session.1d53624d47d2df3c end -/

end
end Statlib.Imported

