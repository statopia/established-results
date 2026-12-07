import Statlib.Nonparametric.Approximation.Metric
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3931315607_b0270587_15dba1f7
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ExternalNodes.Node_6515c10a3b2a6920f75d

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
theorem statopia_math_node_4132921974_a3a12156 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
    (b1 beta r : ℝ) (hb1 : 0 < b1) (hbeta : 0 ≤ beta) (hr : 0 < r)
    (hf0_meas : Measurable f0)
    (hF_meas : IsMeasurableClass 𝓕)
    (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (hF_bound : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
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
    (hsig_law : ∀ i j, μ.real {ω | σ ω i j = 1} = (1 / 2 : ℝ))
    (hsig_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => σ ω p.1 p.2) μ)
    (hsig_aX_ind : Indep (noiseBlock σ)
      (MeasurableSpace.comap
        (fun ω => fun p : Fin n × Fin m => (a ω p.1 p.2, X ω p.1 p.2))
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ × 𝒳))) μ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ
      ≤ 4 * beta * ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ := by
  /- @proof-region region.target-node.session.c365759c6b7b0446 begin -/
  intro 𝒳 _ Ωp _ n m hn hm μ hμ Px hPx 𝓕 f0 b1 beta r hb1 hbeta hr hf0_meas hF_meas hf0_bound
    hF_bound X a σ hX_meas hX_ind hX_law ha_meas ha_int ha_mean ha_ind ha_bound haX_ind hsig_meas
    hsig_rad hsig_law hsig_ind hsig_aX_ind G hG
  classical
  have hae : ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin m), |a ω i j| ≤ 2 * beta := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ha_bound i j
  have hbeta2 : (0 : ℝ) ≤ 2 * beta := by linarith
  set c : ℝ := (Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ with hc
  have hcpos : 0 ≤ c := by
    rw [hc]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hDpos : ∀ f : 𝒳 → ℝ, 0 < integratedSquaredError Px f f0 + r := by
    intro f
    have h := Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
    linarith
  have hdiff : ∀ f ∈ G, ∀ x : 𝒳, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 : |f x - f0 x| ≤ |f x| + |f0 x| := by
      rw [sub_eq_add_neg]
      calc |f x + -f0 x| ≤ |f x| + |-f0 x| := abs_add_le _ _
        _ = |f x| + |f0 x| := by rw [abs_neg]
    have h2 := hF_bound f (hG f hf) x
    have h3 := hf0_bound x
    linarith
  have hubd : ∀ f ∈ G, ∀ x : 𝒳,
      |(f x - f0 x) / (integratedSquaredError Px f f0 + r)| ≤ 2 * b1 / r := by
    intro f hf x
    have hD := hDpos f
    have hE : 0 ≤ integratedSquaredError Px f f0 :=
      Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
    have h3 : r ≤ integratedSquaredError Px f f0 + r := by linarith
    have hle : (integratedSquaredError Px f f0 + r)⁻¹ ≤ r⁻¹ := by
      rw [inv_le_inv₀ hD hr]
      exact h3
    calc |(f x - f0 x) / (integratedSquaredError Px f f0 + r)|
        = |f x - f0 x| * (integratedSquaredError Px f f0 + r)⁻¹ := by
          rw [abs_div, abs_of_pos hD, div_eq_mul_inv]
      _ ≤ (2 * b1) * r⁻¹ := by
          exact mul_le_mul (hdiff f hf x) hle (inv_nonneg.mpr (le_of_lt hD)) (by linarith)
      _ = 2 * b1 / r := by rw [div_eq_mul_inv]
  have hsgn : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = (1 : ℝ) := by
    intro b
    cases b <;> simp [repeatedMeasuresRademacherSign]
  have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact mul_pos h1 h2
  have hnmne : ((n : ℝ) * (m : ℝ)) ≠ 0 := by
    exact ne_of_gt hnmpos
  have hC1 : 0 ≤ 2 * b1 / r := le_of_lt (div_pos (by linarith) hr)
  have hinner_gen : ∀ (c : Fin n → Fin m → ℝ) (f : 𝒳 → ℝ) (ω : Ωp) (A : ℝ),
      (∀ i j, |c i j| ≤ A) → 0 ≤ A → f ∈ G →
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
        ≤ A * (2 * b1 / r) := by
    intro c f ω A hc hA0 hf
    have hD := hDpos f
    have hstep : |∑ i : Fin n, ∑ j : Fin m,
          c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
        ≤ ∑ i : Fin n, ∑ j : Fin m, A * (2 * b1 / r) := by
      calc |∑ i : Fin n, ∑ j : Fin m,
            c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
          ≤ ∑ i : Fin n, |∑ j : Fin m,
            c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m,
            |c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, A * (2 * b1 / r) := by
            refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
            have h1 : |c i j * (f (X ω i j) - f0 (X ω i j))| ≤ A * (2 * b1) := by
              rw [abs_mul]
              exact mul_le_mul (hc i j) (hdiff f hf _) (abs_nonneg _) hA0
            have hinv : (integratedSquaredError Px f f0 + r)⁻¹ ≤ r⁻¹ := by
              rw [inv_le_inv₀ hD hr]
              linarith [Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg
                Px f f0]
            calc |c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
                = |c i j * (f (X ω i j) - f0 (X ω i j))| *
                    (integratedSquaredError Px f f0 + r)⁻¹ := by
                  rw [abs_div, abs_of_pos hD, div_eq_mul_inv]
              _ ≤ (A * (2 * b1)) * r⁻¹ := by
                  exact mul_le_mul h1 hinv (inv_nonneg.mpr (le_of_lt hD)) (mul_nonneg hA0 (by linarith))
              _ = A * (2 * b1 / r) := by
                  rw [div_eq_mul_inv]
                  ring
    have hcard : ∑ i : Fin n, ∑ j : Fin m, A * (2 * b1 / r)
        = (n : ℝ) * (m : ℝ) * (A * (2 * b1 / r)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [abs_mul, abs_of_pos (inv_pos.mpr hnmpos)]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
          c i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (A * (2 * b1 / r))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnmpos))
          rw [← hcard]
          exact hstep
      _ = A * (2 * b1 / r) := by
          field_simp
  have hCnn : 0 ≤ 2 * beta * (2 * b1 / r) := mul_nonneg hbeta2 hC1
  have hsup_empty : ∀ (y : (𝒳 → ℝ) → ℝ), (⨆ f ∈ (∅ : Finset (𝒳 → ℝ)), y f) = 0 := by
    intro y
    haveI hne0 : Nonempty (𝒳 → ℝ) := ⟨fun _ => 0⟩
    have hzero : ∀ f : 𝒳 → ℝ, (⨆ (_ : f ∈ (∅ : Finset (𝒳 → ℝ))), y f) = 0 := by
      intro f
      rw [ciSup_neg (by simp), Real.sSup_empty]
    have hval : (⨆ f ∈ (∅ : Finset (𝒳 → ℝ)), y f) = ⨆ _f : (𝒳 → ℝ), (0 : ℝ) := by
      simp only [hzero]
    rw [hval]
    have hbdd : BddAbove (Set.range (fun _ : 𝒳 → ℝ => (0 : ℝ))) :=
      ⟨0, by rintro _ ⟨g, rfl⟩; exact le_refl 0⟩
    refine le_antisymm (ciSup_le (fun f => le_refl 0)) ?_
    simpa using le_ciSup hbdd (fun _ : 𝒳 => (0 : ℝ))
  have hsup_le : ∀ (y : (𝒳 → ℝ) → ℝ) (Cg : ℝ), 0 ≤ Cg → (∀ f ∈ G, y f ≤ Cg) →
      (⨆ f ∈ G, y f) ≤ Cg := by
    intro y Cg hC hy
    haveI hne0 : Nonempty (𝒳 → ℝ) := ⟨fun _ => 0⟩
    refine ciSup_le (fun f => ?_)
    change (⨆ (_ : f ∈ G), y f) ≤ Cg
    by_cases hf : f ∈ G
    · rw [ciSup_pos hf]
      exact hy f hf
    · rw [ciSup_neg hf, Real.sSup_empty]
      exact hC
  have hsup_abs_le : ∀ (y : (𝒳 → ℝ) → ℝ) (Cg : ℝ), 0 ≤ Cg → (∀ f ∈ G, 0 ≤ y f) →
      (∀ f ∈ G, y f ≤ Cg) → |(⨆ f ∈ G, y f)| ≤ Cg := by
    intro y Cg hC hy0 hy
    haveI hne0 : Nonempty (𝒳 → ℝ) := ⟨fun _ => 0⟩
    have hub := hsup_le y Cg hC hy
    have hbdd : BddAbove (Set.range (fun f : 𝒳 → ℝ => ⨆ (_ : f ∈ G), y f)) := by
      refine ⟨Cg, ?_⟩
      rintro _ ⟨f, rfl⟩
      change (⨆ (_ : f ∈ G), y f) ≤ Cg
      by_cases hf : f ∈ G
      · rw [ciSup_pos hf]
        exact hy f hf
      · rw [ciSup_neg hf, Real.sSup_empty]
        exact hC
    have hlb : (0 : ℝ) ≤ ⨆ f ∈ G, y f := by
      have h2 := le_ciSup hbdd (fun _ : 𝒳 => (0 : ℝ))
      have h3 : (0 : ℝ) ≤ ⨆ (_ : (fun _ : 𝒳 => (0 : ℝ)) ∈ G), y (fun _ : 𝒳 => (0 : ℝ)) := by
        by_cases hf : (fun _ : 𝒳 => (0 : ℝ)) ∈ G
        · rw [ciSup_pos hf]
          exact hy0 _ hf
        · rw [ciSup_neg hf, Real.sSup_empty]
      linarith
    rw [abs_of_nonneg hlb]
    exact hub
  have hsup : ∀ (y : (𝒳 → ℝ) → ℝ) (hne : G.Nonempty), (∀ f ∈ G, 0 ≤ y f) →
      (⨆ f ∈ G, y f) = ⨆ f : {f // f ∈ G}, y f.1 := by
    intro y hne hy0
    haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hbdd : BddAbove (Set.range (fun f : {f // f ∈ G} => y f.1)) :=
      (Set.finite_range (fun f : {f // f ∈ G} => y f.1)).bddAbove
    have hjunk : sSup (∅ : Set ℝ) ≤ ⨆ f : {f // f ∈ G}, y f.1 := by
      rw [Real.sSup_empty]
      have h2 := le_ciSup hbdd ⟨hne.choose, hne.choose_spec⟩
      exact le_trans (hy0 _ hne.choose_spec) h2
    exact (ciSup_subtype hbdd hjunk).symm
  set Aint : Ωp → ℝ := fun ω => ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)| with hAint
  set Bint : Ωp → ℝ := fun ω => ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        σ ω i j * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)| with hBint
  set Lint : (Fin n × Fin m → Bool) → Ωp → ℝ := fun s ω => ⨆ f ∈ G,
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (s (i, j)) * a ω i j * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)| with hLint
  set Rint : (Fin n × Fin m → Bool) → Ωp → ℝ := fun s ω => ⨆ f ∈ G,
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (s (i, j)) * (f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)| with hRint
  have hpt : ∀ᵐ ω ∂μ, (∑ s : Fin n × Fin m → Bool, Lint s ω) ≤
      4 * beta * ∑ s : Fin n × Fin m → Bool, Rint s ω := by
    have hNpos : 0 < n * m := Nat.mul_pos (by omega) (by omega)
    let e : Fin (n * m) ≃ (Fin n × Fin m) := (finProdFinEquiv).symm
    by_cases hGne : G.Nonempty
    · filter_upwards [hae] with ω hω
      let u : Fin n × Fin m → (𝒳 → ℝ) → ℝ := fun p f =>
        (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) * (integratedSquaredError Px f f0 + r)⁻¹
      let Om : Set (Fin (n * m) → ℝ) :=
        (fun f : 𝒳 → ℝ => fun k : Fin (n * m) => u (e k) f) '' (↑G : Set (𝒳 → ℝ))
      let Phi : Fin (n * m) → ℝ → ℝ := fun k s => a ω (e k).1 (e k).2 * s
      have hOmbdd : Bornology.IsBounded Om := by
        have hfin : Om.Finite :=
          G.finite_toSet.image (fun f : 𝒳 → ℝ => fun k : Fin (n * m) => u (e k) f)
        exact hfin.isBounded
      have hreindex : ∀ F : (Fin (n * m) → Bool) → ℝ,
          (∑ σ : Fin (n * m) → Bool, F σ) = ∑ s : Fin n × Fin m → Bool, F (fun k => s (e k)) := by
        intro F
        refine Finset.sum_bij (fun (σ : Fin (n * m) → Bool) (_ : σ ∈ Finset.univ) =>
          fun p : Fin n × Fin m => σ (e.symm p)) (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a1 _ a2 _ h
          funext k
          have h2 := congrFun h (e k)
          simpa using h2
        · intro b _
          exact ⟨fun k => b (e k), Finset.mem_univ _, by funext p; simp⟩
        · intro a _
          congr 1
          funext k
          simp
      have hreindex2 : ∀ g : Fin n × Fin m → ℝ,
          (∑ k : Fin (n * m), g (e k)) = ∑ i : Fin n, ∑ j : Fin m, g (i, j) := by
        intro g
        have h1 : (∑ k : Fin (n * m), g (e k)) = ∑ p : Fin n × Fin m, g p := by
          refine Finset.sum_bij (fun (k : Fin (n * m)) (_ : k ∈ Finset.univ) => e k)
            (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a1 _ a2 _ h
            exact e.injective h
          · intro b _
            exact ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩
          · intro a _
            rfl
        rw [h1, Fintype.sum_prod_type]
      haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
      have hsupOm : ∀ H : (Fin (n * m) → ℝ) → ℝ,
          (∀ f ∈ G, 0 ≤ H (fun k => u (e k) f)) →
          BddAbove (Set.range (fun f : {f // f ∈ G} => H (fun k => u (e k) f.1))) →
          BddAbove (Set.range (fun t : {t : Fin (n * m) → ℝ // t ∈ Om} => H t.1)) →
          (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}), H t.1) =
            ⨆ f : {f // f ∈ G}, H (fun k => u (e k) f.1) := by
        intro H hH0 hb1 hb2
        haveI hne2 : Nonempty {t : Fin (n * m) → ℝ // t ∈ Om} :=
          ⟨⟨fun k => u (e k) hGne.choose, hGne.choose, hGne.choose_spec, rfl⟩⟩
        refine le_antisymm (ciSup_le (fun t => ?_)) (ciSup_le (fun f => ?_))
        · obtain ⟨g, hg, hgt⟩ := t.2
          rw [← hgt]
          exact le_ciSup hb1 ⟨g, hg⟩
        · exact le_ciSup hb2 ⟨fun k => u (e k) f.1, f.1, f.2, rfl⟩
      have hLip : ∀ k (s t : ℝ), |Phi k s - Phi k t| ≤ 2 * beta * |s - t| := by
        intro k s t
        have hk : |a ω (e k).1 (e k).2| ≤ 2 * beta := hω (e k).1 (e k).2
        show |a ω (e k).1 (e k).2 * s - a ω (e k).1 (e k).2 * t| ≤ 2 * beta * |s - t|
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      have hmain := ext_model_1 (n * m) hNpos Om hOmbdd (2 * beta) hbeta2 Phi hLip
        (fun k => mul_zero _)
      have hA : (Fintype.card (Fin (n * m) → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin (n * m) → Bool,
            ⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (σ k) * Phi k (t.1 k)|
          = c * ∑ s : Fin n × Fin m → Bool, Lint s ω := by
        have hPhiU : ∀ (k : Fin (n * m)) (x : ℝ), Phi k x = a ω (e k).1 (e k).2 * x :=
          fun k x => rfl
        have hconv : ∀ (s : Fin n × Fin m → Bool) (f : 𝒳 → ℝ),
            |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * Phi k (u (e k) f)|
              = |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                    (f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r)| := by
          intro s f
          congr 1
          rw [Nat.cast_mul]
          simp only [hPhiU]
          rw [hreindex2 (fun p => repeatedMeasuresRademacherSign (s p) *
            (a ω p.1 p.2 * u p f))]
          congr 1
          apply Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
          intro i _
          apply Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
          intro j _
          show repeatedMeasuresRademacherSign (s (i, j)) * (a ω i j * u (i, j) f)
            = repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)
          show repeatedMeasuresRademacherSign (s (i, j)) *
              (a ω i j * ((f (X ω i j) - f0 (X ω i j)) *
                (integratedSquaredError Px f f0 + r)⁻¹))
            = repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                (f (X ω i j) - f0 (X ω i j)) * (integratedSquaredError Px f f0 + r)⁻¹
          ring
        have hterm : ∀ s : Fin n × Fin m → Bool,
            (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * Phi k (t.1 k)|)
              = Lint s ω := by
          intro s
          have hb : ∀ f ∈ G, |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * Phi k (u (e k) f)|
              ≤ 2 * beta * (2 * b1 / r) := by
            intro f hf
            rw [hconv s f]
            have hcc : ∀ i j, |repeatedMeasuresRademacherSign (s (i, j)) * a ω i j| ≤ 2 * beta := by
              intro i j
              rw [abs_mul, hsgn, one_mul]
              exact hω i j
            exact hinner_gen (fun i j => repeatedMeasuresRademacherSign (s (i, j)) * a ω i j)
              f ω (2 * beta) hcc hbeta2 hf
          have hb1 : BddAbove (Set.range (fun f : {f // f ∈ G} =>
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * Phi k (u (e k) f.1)|
              )) := ⟨2 * beta * (2 * b1 / r), by
            rintro _ ⟨f, rfl⟩
            exact hb f.1 f.2⟩
          have hb2 : BddAbove (Set.range (fun t : {t : Fin (n * m) → ℝ // t ∈ Om} =>
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * Phi k (t.1 k)|
              )) := ⟨2 * beta * (2 * b1 / r), by
            rintro _ ⟨t, rfl⟩
            show |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * Phi k (t.1 k)|
              ≤ 2 * beta * (2 * b1 / r)
            obtain ⟨g, hg, hgt⟩ := t.2
            rw [← hgt]
            exact hb g hg⟩
          calc (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
                |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                  repeatedMeasuresRademacherSign (s (e k)) * Phi k (t.1 k)|)
              = ⨆ f : {f // f ∈ G},
                  |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                    repeatedMeasuresRademacherSign (s (e k)) * Phi k (u (e k) f.1)| :=
                hsupOm (fun t : Fin (n * m) → ℝ =>
                  |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                    repeatedMeasuresRademacherSign (s (e k)) * Phi k (t k)|)
                  (fun f hf => abs_nonneg _) hb1 hb2
            _ = ⨆ f : {f // f ∈ G},
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                      (f.1 (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f.1 f0 + r)| := by
                refine iSup_congr (fun f => ?_)
                exact hconv s f.1
            _ = Lint s ω := by
                rw [hLint]
                show (⨆ f : {f // f ∈ G}, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                      (f.1 (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f.1 f0 + r)|)
                  = ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                      (f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r)|
                exact (hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
                      (g (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px g f0 + r)|) hGne
                  (fun g hg => abs_nonneg _)).symm
        have hstep : (∑ s : Fin n × Fin m → Bool,
            (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign ((fun k => s (e k)) k) * Phi k (t.1 k)|
              )) = ∑ s : Fin n × Fin m → Bool, Lint s ω :=
          Finset.sum_congr rfl (fun s _ => hterm s)
        rw [hreindex (fun σ => ⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
            |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (σ k) * Phi k (t.1 k)|), hstep]
        have hcard : Fintype.card (Fin (n * m) → Bool) =
            Fintype.card (Fin n × Fin m → Bool) := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
        rw [hc, hcard]
      have hB : (Fintype.card (Fin (n * m) → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin (n * m) → Bool,
            ⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (σ k) * t.1 k|
          = c * ∑ s : Fin n × Fin m → Bool, Rint s ω := by
        have hconv : ∀ (s : Fin n × Fin m → Bool) (f : 𝒳 → ℝ),
            |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * u (e k) f|
              = |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (s (i, j)) *
                    (f (X ω i j) - f0 (X ω i j)) /
                      (integratedSquaredError Px f f0 + r)| := by
          intro s f
          congr 1
          rw [Nat.cast_mul]
          rw [hreindex2 (fun p => repeatedMeasuresRademacherSign (s p) * u p f)]
          congr 1
          apply Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
          intro i _
          apply Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
          intro j _
          show repeatedMeasuresRademacherSign (s (i, j)) * u (i, j) f
            = repeatedMeasuresRademacherSign (s (i, j)) *
                (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)
          show repeatedMeasuresRademacherSign (s (i, j)) *
              ((f (X ω i j) - f0 (X ω i j)) * (integratedSquaredError Px f f0 + r)⁻¹)
            = repeatedMeasuresRademacherSign (s (i, j)) *
                (f (X ω i j) - f0 (X ω i j)) * (integratedSquaredError Px f f0 + r)⁻¹
          ring
        have hterm : ∀ s : Fin n × Fin m → Bool,
            (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * t.1 k|)
              = Rint s ω := by
          intro s
          have hb : ∀ f ∈ G, |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * u (e k) f| ≤ 2 * b1 / r := by
            intro f hf
            rw [hconv s f]
            have hcc : ∀ i j, |repeatedMeasuresRademacherSign (s (i, j))| ≤ (1 : ℝ) := by
              intro i j
              exact le_of_eq (hsgn (s (i, j)))
            have h := hinner_gen (fun i j => repeatedMeasuresRademacherSign (s (i, j)))
              f ω 1 hcc zero_le_one hf
            simpa using h
          have hb1 : BddAbove (Set.range (fun f : {f // f ∈ G} =>
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * u (e k) f.1|
              )) := ⟨2 * b1 / r, by
            rintro _ ⟨f, rfl⟩
            exact hb f.1 f.2⟩
          have hb2 : BddAbove (Set.range (fun t : {t : Fin (n * m) → ℝ // t ∈ Om} =>
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign (s (e k)) * t.1 k|
              )) := ⟨2 * b1 / r, by
            rintro _ ⟨t, rfl⟩
            show |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (s (e k)) * t.1 k| ≤ 2 * b1 / r
            obtain ⟨g, hg, hgt⟩ := t.2
            rw [← hgt]
            exact hb g hg⟩
          calc (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
                |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                  repeatedMeasuresRademacherSign (s (e k)) * t.1 k|)
              = ⨆ f : {f // f ∈ G},
                  |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                    repeatedMeasuresRademacherSign (s (e k)) * u (e k) f.1| :=
                hsupOm (fun t : Fin (n * m) → ℝ =>
                  |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                    repeatedMeasuresRademacherSign (s (e k)) * t k|)
                  (fun f hf => abs_nonneg _) hb1 hb2
            _ = ⨆ f : {f // f ∈ G},
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) *
                      (f.1 (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f.1 f0 + r)| := by
                refine iSup_congr (fun f => ?_)
                exact hconv s f.1
            _ = Rint s ω := by
                rw [hRint]
                show (⨆ f : {f // f ∈ G}, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) *
                      (f.1 (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f.1 f0 + r)|)
                  = ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) *
                      (f (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px f f0 + r)|
                exact (hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (s (i, j)) *
                      (g (X ω i j) - f0 (X ω i j)) /
                        (integratedSquaredError Px g f0 + r)|) hGne
                  (fun g hg => abs_nonneg _)).symm
        have hstep : (∑ s : Fin n × Fin m → Bool,
            (⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
              |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
                repeatedMeasuresRademacherSign ((fun k => s (e k)) k) * t.1 k|
              )) = ∑ s : Fin n × Fin m → Bool, Rint s ω :=
          Finset.sum_congr rfl (fun s _ => hterm s)
        rw [hreindex (fun σ => ⨆ (t : {t : Fin (n * m) → ℝ // t ∈ Om}),
            |(((n * m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n * m),
              repeatedMeasuresRademacherSign (σ k) * t.1 k|), hstep]
        have hcard : Fintype.card (Fin (n * m) → Bool) =
            Fintype.card (Fin n × Fin m → Bool) := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
        rw [hc, hcard]
      rw [hA, hB] at hmain
      have hcpos' : (0 : ℝ) < c := by
        rw [hc]
        refine inv_pos.mpr ?_
        have h0 : 0 < Fintype.card (Fin n × Fin m → Bool) := Fintype.card_pos
        exact_mod_cast h0
      by_contra hcon
      push_neg at hcon
      have h3 : c * (4 * beta * ∑ s : Fin n × Fin m → Bool, Rint s ω) <
          c * (∑ s : Fin n × Fin m → Bool, Lint s ω) :=
        mul_lt_mul_of_pos_left hcon hcpos'
      have h4 : c * (∑ s : Fin n × Fin m → Bool, Lint s ω) ≤
          2 * (2 * beta) * (c * ∑ s : Fin n × Fin m → Bool, Rint s ω) := hmain
      nlinarith [h3, h4]
    · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
      filter_upwards with ω
      have hzeroL : ∀ s : Fin n × Fin m → Bool, Lint s ω = (0 : ℝ) := by
        intro s
        show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)|) = 0
        rw [hGnil]
        exact hsup_empty _
      have hzeroR : ∀ s : Fin n × Fin m → Bool, Rint s ω = (0 : ℝ) := by
        intro s
        show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)|) = 0
        rw [hGnil]
        exact hsup_empty _
      simp [hzeroL, hzeroR]
  have hintL' : ∀ s : Fin n × Fin m → Bool, Integrable (fun ω => Lint s ω) μ := by
    intro s
    by_cases hGne : G.Nonempty
    · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
      have hYmeas : ∀ f : {f // f ∈ G}, Measurable (fun ω : Ωp =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) := by
        intro f
        have hfm : Measurable f.1 := hF_meas f.1 (hG f.1 f.2)
        have hterm : ∀ i j,
            Measurable (fun ω : Ωp => repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)) := by
          intro i j
          have h1 : Measurable (fun ω : Ωp => f.1 (X ω i j) - f0 (X ω i j)) :=
            (hfm.comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
          have h2 : Measurable (fun ω : Ωp =>
              repeatedMeasuresRademacherSign (s (i, j)) * a ω i j) :=
            measurable_const.mul (ha_meas i j)
          exact (h2.mul h1).div_const _
        have hsum : Measurable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)) := by
          refine Finset.measurable_sum _ (fun i _ => ?_)
          exact Finset.measurable_sum _ (fun j _ => hterm i j)
        exact (hsum.const_mul _).abs
      have heq : (fun ω => Lint s ω) = fun ω => ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| := by
        funext ω
        simp only [hLint]
        exact hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j * (g (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
      rw [heq]
      have hmeas : Measurable (fun ω => ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) := by
        exact Measurable.iSup hYmeas
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        (2 * beta * (2 * b1 / r)) ?_
      filter_upwards [hae] with ω hω
      have hb : ∀ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| ≤ 2 * beta * (2 * b1 / r) := by
        intro f
        have hcc : ∀ i j, |repeatedMeasuresRademacherSign (s (i, j)) * a ω i j| ≤ 2 * beta := by
          intro i j
          rw [abs_mul, hsgn, one_mul]
          exact hω i j
        exact hinner_gen (fun i j => repeatedMeasuresRademacherSign (s (i, j)) * a ω i j)
          f.1 ω (2 * beta) hcc hbeta2 f.2
      have hbdd : BddAbove (Set.range (fun f : {f // f ∈ G} =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|)) :=
        ⟨2 * beta * (2 * b1 / r), by
          rintro _ ⟨f, rfl⟩
          exact hb f⟩
      rw [Real.norm_eq_abs]
      have hle : (⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) ≤ 2 * beta * (2 * b1 / r) :=
        ciSup_le hb
      have hge : (0 : ℝ) ≤ ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * a ω i j *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| :=
        le_trans (abs_nonneg _) (le_ciSup hbdd ⟨hGne.choose, hGne.choose_spec⟩)
      rw [abs_of_nonneg hge]
      exact hle
    · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
      have hzero : (fun ω => Lint s ω) = fun _ => (0 : ℝ) := by
        funext ω
        simp only [hLint]
        rw [hGnil]
        exact hsup_empty _
      rw [hzero]
      exact integrable_zero _ _ _
  have hintR' : ∀ s : Fin n × Fin m → Bool, Integrable (fun ω => Rint s ω) μ := by
    intro s
    by_cases hGne : G.Nonempty
    · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
      have hYmeas : ∀ f : {f // f ∈ G}, Measurable (fun ω : Ωp =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) := by
        intro f
        have hfm : Measurable f.1 := hF_meas f.1 (hG f.1 f.2)
        have hterm : ∀ i j,
            Measurable (fun ω : Ωp => repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)) := by
          intro i j
          have h1 : Measurable (fun ω : Ωp => f.1 (X ω i j) - f0 (X ω i j)) :=
            (hfm.comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
          exact (measurable_const.mul h1).div_const _
        have hsum : Measurable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)) := by
          refine Finset.measurable_sum _ (fun i _ => ?_)
          exact Finset.measurable_sum _ (fun j _ => hterm i j)
        exact (hsum.const_mul _).abs
      have heq : (fun ω => Rint s ω) = fun ω => ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| := by
        funext ω
        simp only [hRint]
        exact hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) * (g (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
      rw [heq]
      have hmeas : Measurable (fun ω => ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) := by
        exact Measurable.iSup hYmeas
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * b1 / r) ?_
      filter_upwards with ω
      have hb : ∀ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| ≤ 2 * b1 / r := by
        intro f
        have hcc : ∀ i j, |repeatedMeasuresRademacherSign (s (i, j))| ≤ (1 : ℝ) := by
          intro i j
          exact le_of_eq (hsgn (s (i, j)))
        have h := hinner_gen (fun i j => repeatedMeasuresRademacherSign (s (i, j)))
          f.1 ω 1 hcc zero_le_one f.2
        simpa using h
      have hbdd : BddAbove (Set.range (fun f : {f // f ∈ G} =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|)) :=
        ⟨2 * b1 / r, by
          rintro _ ⟨f, rfl⟩
          exact hb f⟩
      rw [Real.norm_eq_abs]
      have hle : (⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)|) ≤ 2 * b1 / r :=
        ciSup_le hb
      have hge : (0 : ℝ) ≤ ⨆ f : {f // f ∈ G},
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (s (i, j)) *
              (f.1 (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f.1 f0 + r)| :=
        le_trans (abs_nonneg _) (le_ciSup hbdd ⟨hGne.choose, hGne.choose_spec⟩)
      rw [abs_of_nonneg hge]
      exact hle
    · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
      have hzero : (fun ω => Rint s ω) = fun _ => (0 : ℝ) := by
        funext ω
        simp only [hRint]
        rw [hGnil]
        exact hsup_empty _
      rw [hzero]
      exact integrable_zero _ _ _
  have hintL : Integrable (fun ω => ∑ s : Fin n × Fin m → Bool, Lint s ω) μ :=
    integrable_finset_sum (Finset.univ : Finset (Fin n × Fin m → Bool))
      (f := fun (s : Fin n × Fin m → Bool) => Lint s) (fun s _ => hintL' s)
  have hintR : Integrable (fun ω => ∑ s : Fin n × Fin m → Bool, Rint s ω) μ :=
    integrable_finset_sum (Finset.univ : Finset (Fin n × Fin m → Bool))
      (f := fun (s : Fin n × Fin m → Bool) => Rint s) (fun s _ => hintR' s)
  have hL : ∫ ω, Aint ω ∂μ = c * ∑ s : Fin n × Fin m → Bool, ∫ ω, Lint s ω ∂μ := by
    haveI hprob : IsProbabilityMeasure μ := hμ
    let Y : Ωp → Fin n × Fin m → ℝ × 𝒳 := fun ω p => (a ω p.1 p.2, X ω p.1 p.2)
    let Psi : (Fin n × Fin m → ℝ) → (Fin n × Fin m → ℝ × 𝒳) → ℝ := fun t y =>
      ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        t (i, j) * (y (i, j)).1 * (f ((y (i, j)).2) - f0 ((y (i, j)).2)) /
          (integratedSquaredError Px f f0 + r)|
    have hYmeas : Measurable Y := by
      rw [measurable_pi_iff]
      intro p
      exact (ha_meas p.1 p.2).prod (hX_meas p.1 p.2)
    have hPsimeas : Measurable (Function.uncurry Psi) := by
      by_cases hGne : G.Nonempty
      · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
        have hterm : ∀ f : {f // f ∈ G},
            Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                q.1 (i, j) * (q.2 (i, j)).1 *
                  (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                  (integratedSquaredError Px f.1 f0 + r)|) := by
          intro f
          have hfm : Measurable f.1 := hF_meas f.1 (hG f.1 f.2)
          have htermsum : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              ∑ i : Fin n, ∑ j : Fin m,
                q.1 (i, j) * (q.2 (i, j)).1 *
                  (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                  (integratedSquaredError Px f.1 f0 + r)) := by
            refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
            have hq2 : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                q.2 (i, j)) :=
              (measurable_pi_apply (i, j)).comp measurable_snd
            have hxc : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                (q.2 (i, j)).2) := measurable_snd.comp hq2
            have hya : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                (q.2 (i, j)).1) := measurable_fst.comp hq2
            have htc : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                q.1 (i, j)) :=
              (measurable_pi_apply (i, j)).comp measurable_fst
            exact ((htc.mul hya).mul ((hfm.comp hxc).sub (hf0_meas.comp hxc))).div_const _
          exact (htermsum.const_mul _).abs
        have heq : Function.uncurry Psi =
            fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              ⨆ f : {f // f ∈ G},
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  q.1 (i, j) * (q.2 (i, j)).1 *
                    (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                    (integratedSquaredError Px f.1 f0 + r)| := by
          funext q
          exact hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              q.1 (i, j) * (q.2 (i, j)).1 *
                (g ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
        rw [heq]
        exact Measurable.iSup hterm
      · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
        have hzero : Function.uncurry Psi =
            fun _ : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) => (0 : ℝ) := by
          funext q
          show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              q.1 (i, j) * (q.2 (i, j)).1 *
                (f ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                (integratedSquaredError Px f f0 + r)|) = 0
          rw [hGnil]
          exact hsup_empty _
        rw [hzero]
        exact measurable_const
    have hIntFree : Integrable (fun ω => Psi (fun p => σ ω p.1 p.2) (Y ω)) μ := by
      have hσarr : Measurable (fun ω : Ωp => fun p : Fin n × Fin m => σ ω p.1 p.2) :=
        measurable_pi_iff.mpr (fun p => hsig_meas p.1 p.2)
      have hcomp : Measurable (fun ω =>
          Function.uncurry Psi ((fun p : Fin n × Fin m => σ ω p.1 p.2), Y ω)) :=
        hPsimeas.comp (hσarr.prod hYmeas)
      by_cases hGne : G.Nonempty
      · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
        refine Integrable.of_bound hcomp.aestronglyMeasurable (2 * beta * (2 * b1 / r)) ?_
        filter_upwards [hae] with ω hω
        have hval : Psi (fun p => σ ω p.1 p.2) (Y ω) = ⨆ f : {f // f ∈ G},
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                σ ω i j * a ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f.1 f0 + r)| :=
          hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (g (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
        have hb : ∀ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)| ≤ 2 * beta * (2 * b1 / r) := by
          intro f
          have hcc : ∀ i j, |σ ω i j * a ω i j| ≤ 2 * beta := by
            intro i j
            have hs : |σ ω i j| = 1 := by
              rcases hsig_rad i j ω with h | h <;> rw [h] <;> norm_num
            rw [abs_mul, hs, one_mul]
            exact hω i j
          exact hinner_gen (fun i j => σ ω i j * a ω i j) f.1 ω (2 * beta) hcc hbeta2 f.2
        have hbdd : BddAbove (Set.range (fun f : {f // f ∈ G} =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)|)) :=
          ⟨2 * beta * (2 * b1 / r), by
            rintro _ ⟨f, rfl⟩
            exact hb f⟩
        rw [Real.norm_eq_abs, hval]
        have hle : (⨆ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)|) ≤ 2 * beta * (2 * b1 / r) :=
          ciSup_le hb
        have hge : (0 : ℝ) ≤ ⨆ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)| :=
          le_trans (abs_nonneg _) (le_ciSup hbdd ⟨hGne.choose, hGne.choose_spec⟩)
        rw [abs_of_nonneg hge]
        exact hle
      · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
        have hzero : (fun ω => Psi (fun p => σ ω p.1 p.2) (Y ω)) = fun _ => (0 : ℝ) := by
          funext ω
          show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r)|) = 0
          rw [hGnil]
          exact hsup_empty _
        rw [hzero]
        exact integrable_zero _ _ _
    have hIntPat : ∀ s : Fin n × Fin m → Bool,
        Integrable (fun ω => Psi (fun p => repeatedMeasuresRademacherSign (s p)) (Y ω)) μ := by
      intro s
      exact hintL' s
    have hmain := statopia_math_node_3931315607_b0270587 (ι := Fin n × Fin m) μ
      (fun ω p => σ ω p.1 p.2) (fun p => hsig_meas p.1 p.2) hsig_ind
      (fun p => hsig_rad p.1 p.2) (fun p => hsig_law p.1 p.2)
      Y hYmeas hsig_aX_ind Psi hPsimeas hIntFree hIntPat
    simpa [Psi, Y, Aint, Lint, c] using hmain
  have hR : ∫ ω, Bint ω ∂μ = c * ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ := by
    haveI hprob : IsProbabilityMeasure μ := hμ
    let Y : Ωp → Fin n × Fin m → ℝ × 𝒳 := fun ω p => (a ω p.1 p.2, X ω p.1 p.2)
    let Psi : (Fin n × Fin m → ℝ) → (Fin n × Fin m → ℝ × 𝒳) → ℝ := fun t y =>
      ⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        t (i, j) * (f ((y (i, j)).2) - f0 ((y (i, j)).2)) /
          (integratedSquaredError Px f f0 + r)|
    have hYmeas : Measurable Y := by
      rw [measurable_pi_iff]
      intro p
      exact (ha_meas p.1 p.2).prod (hX_meas p.1 p.2)
    have hPsimeas : Measurable (Function.uncurry Psi) := by
      by_cases hGne : G.Nonempty
      · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
        have hterm : ∀ f : {f // f ∈ G},
            Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                q.1 (i, j) * (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                  (integratedSquaredError Px f.1 f0 + r)|) := by
          intro f
          have hfm : Measurable f.1 := hF_meas f.1 (hG f.1 f.2)
          have htermsum : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              ∑ i : Fin n, ∑ j : Fin m,
                q.1 (i, j) * (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                  (integratedSquaredError Px f.1 f0 + r)) := by
            refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
            have hq2 : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                q.2 (i, j)) :=
              (measurable_pi_apply (i, j)).comp measurable_snd
            have hxc : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                (q.2 (i, j)).2) := measurable_snd.comp hq2
            have htc : Measurable (fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
                q.1 (i, j)) :=
              (measurable_pi_apply (i, j)).comp measurable_fst
            exact (htc.mul ((hfm.comp hxc).sub (hf0_meas.comp hxc))).div_const _
          exact (htermsum.const_mul _).abs
        have heq : Function.uncurry Psi =
            fun q : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) =>
              ⨆ f : {f // f ∈ G},
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  q.1 (i, j) * (f.1 ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                    (integratedSquaredError Px f.1 f0 + r)| := by
          funext q
          exact hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              q.1 (i, j) * (g ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
        rw [heq]
        exact Measurable.iSup hterm
      · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
        have hzero : Function.uncurry Psi =
            fun _ : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ × 𝒳) => (0 : ℝ) := by
          funext q
          show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              q.1 (i, j) * (f ((q.2 (i, j)).2) - f0 ((q.2 (i, j)).2)) /
                (integratedSquaredError Px f f0 + r)|) = 0
          rw [hGnil]
          exact hsup_empty _
        rw [hzero]
        exact measurable_const
    have hIntFree : Integrable (fun ω => Psi (fun p => σ ω p.1 p.2) (Y ω)) μ := by
      have hσarr : Measurable (fun ω : Ωp => fun p : Fin n × Fin m => σ ω p.1 p.2) :=
        measurable_pi_iff.mpr (fun p => hsig_meas p.1 p.2)
      have hcomp : Measurable (fun ω =>
          Function.uncurry Psi ((fun p : Fin n × Fin m => σ ω p.1 p.2), Y ω)) :=
        hPsimeas.comp (hσarr.prod hYmeas)
      by_cases hGne : G.Nonempty
      · haveI hne' : Nonempty {f // f ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
        refine Integrable.of_bound hcomp.aestronglyMeasurable (2 * b1 / r) ?_
        filter_upwards with ω
        have hval : Psi (fun p => σ ω p.1 p.2) (Y ω) = ⨆ f : {f // f ∈ G},
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                σ ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f.1 f0 + r)| :=
          hsup (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (g (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px g f0 + r)|) hGne (fun g hg => abs_nonneg _)
        have hb : ∀ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)| ≤ 2 * b1 / r := by
          intro f
          have hcc : ∀ i j, |σ ω i j| ≤ (1 : ℝ) := by
            intro i j
            rcases hsig_rad i j ω with h | h <;> rw [h] <;> norm_num
          have h := hinner_gen (fun i j => σ ω i j) f.1 ω 1 hcc zero_le_one f.2
          simpa using h
        have hbdd : BddAbove (Set.range (fun f : {f // f ∈ G} =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)|)) :=
          ⟨2 * b1 / r, by
            rintro _ ⟨f, rfl⟩
            exact hb f⟩
        rw [Real.norm_eq_abs, hval]
        have hle : (⨆ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)|) ≤ 2 * b1 / r :=
          ciSup_le hb
        have hge : (0 : ℝ) ≤ ⨆ f : {f // f ∈ G},
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (f.1 (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f.1 f0 + r)| :=
          le_trans (abs_nonneg _) (le_ciSup hbdd ⟨hGne.choose, hGne.choose_spec⟩)
        rw [abs_of_nonneg hge]
        exact hle
      · have hGnil : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
        have hzero : (fun ω => Psi (fun p => σ ω p.1 p.2) (Y ω)) = fun _ => (0 : ℝ) := by
          funext ω
          show (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              σ ω i j * (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r)|) = 0
          rw [hGnil]
          exact hsup_empty _
        rw [hzero]
        exact integrable_zero _ _ _
    have hIntPat : ∀ s : Fin n × Fin m → Bool,
        Integrable (fun ω => Psi (fun p => repeatedMeasuresRademacherSign (s p)) (Y ω)) μ := by
      intro s
      exact hintR' s
    have hmain := statopia_math_node_3931315607_b0270587 (ι := Fin n × Fin m) μ
      (fun ω p => σ ω p.1 p.2) (fun p => hsig_meas p.1 p.2) hsig_ind
      (fun p => hsig_rad p.1 p.2) (fun p => hsig_law p.1 p.2)
      Y hYmeas hsig_aX_ind Psi hPsimeas hIntFree hIntPat
    simpa [Psi, Y, Bint, Rint, c] using hmain
  have hsumL : ∫ ω, (∑ s : Fin n × Fin m → Bool, Lint s ω) ∂μ =
      ∑ s : Fin n × Fin m → Bool, ∫ ω, Lint s ω ∂μ := by
    rw [integral_finset_sum]
    intro s _
    exact hintL' s
  have hsumR : ∫ ω, (∑ s : Fin n × Fin m → Bool, Rint s ω) ∂μ =
      ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ := by
    rw [integral_finset_sum]
    intro s _
    exact hintR' s
  have hintR4 : Integrable (fun ω => 4 * beta * (∑ s : Fin n × Fin m → Bool, Rint s ω)) μ :=
    hintR.const_mul (4 * beta)
  have hmono : ∫ ω, (∑ s : Fin n × Fin m → Bool, Lint s ω) ∂μ ≤
      ∫ ω, 4 * beta * (∑ s : Fin n × Fin m → Bool, Rint s ω) ∂μ :=
    integral_mono_ae hintL hintR4 hpt
  have hsumR4 : ∫ ω, 4 * beta * (∑ s : Fin n × Fin m → Bool, Rint s ω) ∂μ =
      4 * beta * ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ := by
    have hsm := hintR.integral_smul (4 * beta)
    rw [← hsumR]
    simpa using hsm
  have hkey : ∑ s : Fin n × Fin m → Bool, ∫ ω, Lint s ω ∂μ ≤
      4 * beta * ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ := by
    rw [← hsumL, ← hsumR4]
    exact hmono
  have hmain : ∫ ω, Aint ω ∂μ ≤ 4 * beta * ∫ ω, Bint ω ∂μ := by
    rw [hL, hR]
    have hstep := mul_le_mul_of_nonneg_left hkey hcpos
    calc c * ∑ s : Fin n × Fin m → Bool, ∫ ω, Lint s ω ∂μ
        ≤ c * (4 * beta * ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ) := hstep
      _ = 4 * beta * (c * ∑ s : Fin n × Fin m → Bool, ∫ ω, Rint s ω ∂μ) := by ring
  simp only [hAint, hBint] at hmain
  exact hmain
  /- @proof-region region.target-node.session.c365759c6b7b0446 end -/

end
end Statlib.Imported

