import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1161082266_0ace8dd9_f735db77

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_design_column_extrema_ae_9c3a8874 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ) (hnPos : ∀ k : ℕ, 0 < n k) (hpPos : ∀ k : ℕ, 0 < p k)
    (hnGrowth : ∀ k : ℕ, 2 ^ k ≤ n k)
    (K : ℝ) (hK : 0 < K)
    (hAspect : ∀ᶠ k : ℕ in atTop, (p k : ℝ) ≤ K * (n k : ℝ))
    (A : ∀ k : ℕ, Ω → LassoDesign (n k) (p k))
    (hMeas : ∀ k : ℕ, Measurable (A k))
    (hLaw : ∀ k : ℕ, Measure.map (A k) μ =
      Measure.pi (fun _ : Fin (n k) =>
        Measure.pi (fun _ : Fin (p k) => gaussianReal 0 ((n k : ℝ≥0)⁻¹)))),
    let R := fun (k : ℕ) (j : Fin (p k)) (ω : Ω) =>
      Real.sqrt (∑ i : Fin (n k), (A k ω i j) ^ 2)
    ∀ᵐ ω : Ω ∂μ,
      Tendsto (fun k : ℕ => ⨆ j : Fin (p k), R k j ω) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun k : ℕ => ⨅ j : Fin (p k), R k j ω) atTop (𝓝 (1 : ℝ)) := by
  /- @proof-region region.target-node.session.8b1c79fd93f35a8d begin -/
  intro Ω _ μ _ n p hnPos hpPos hnGrowth K hK hAspect A hMeas hLaw R
  let bad (d : ℝ) (k : ℕ) : Set Ω := {ω | ∃ j : Fin (p k), d < |R k j ω - 1|}
  have hsingle (d : ℝ) (hd : 0 < d) (k : ℕ) (j : Fin (p k)) :
      μ {ω | d < |R k j ω - 1|} ≤ ENNReal.ofReal (60 / (d^4 * (n k : ℝ)^2)) := by
    let γ : Measure ℝ := gaussianReal 0 ((n k : ℝ≥0)⁻¹)
    have hproj : MeasurePreserving
        (fun a : LassoDesign (n k) (p k) => fun i : Fin (n k) => a i j)
        (Measure.pi (fun _ : Fin (n k) => Measure.pi (fun _ : Fin (p k) => γ)))
        (Measure.pi (fun _ : Fin (n k) => γ)) := by
      exact measurePreserving_pi _ _ (fun _ => measurePreserving_eval (fun _ : Fin (p k) => γ) j)
    let col : Ω → LassoVec (n k) := fun ω i => A k ω i j
    have hmcol : Measurable col := hproj.measurable.comp (hMeas k)
    have hcolLaw : Measure.map col μ = Measure.pi (fun _ : Fin (n k) => γ) := by
      calc
        Measure.map col μ = Measure.map _ (Measure.map (A k) μ) :=
          (Measure.map_map hproj.measurable (hMeas k)).symm
        _ = _ := by
          rw [hLaw k]
          exact hproj.map_eq
    let E : Set (LassoVec (n k)) := {x | d < |Real.sqrt (∑ i : Fin (n k), (x i)^2) - 1|}
    have hE : MeasurableSet E := by
      have hs : Measurable (fun x : LassoVec (n k) => ∑ i : Fin (n k), (x i)^2) :=
        Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const (2 : ℕ))
      exact measurableSet_lt measurable_const (hs.sqrt.sub measurable_const).abs
    change μ (col ⁻¹' E) ≤ _
    rw [← Measure.map_apply hmcol hE, hcolLaw]
    exact gaussian_product_column_norm_tail_0ace8dd9 (n k) (hnPos k) d hd
  have hunion (d : ℝ) (hd : 0 < d) (k : ℕ) :
      μ (bad d k) ≤ ENNReal.ofReal (60 * (p k : ℝ) / (d^4 * (n k : ℝ)^2)) := by
    have heq : bad d k = ⋃ j : Fin (p k), {ω | d < |R k j ω - 1|} := by
      ext ω
      simp [bad]
    rw [heq]
    calc
      _ ≤ ∑' j : Fin (p k), μ {ω | d < |R k j ω - 1|} := measure_iUnion_le _
      _ ≤ ∑' _j : Fin (p k), ENNReal.ofReal (60 / (d^4 * (n k : ℝ)^2)) :=
        ENNReal.tsum_le_tsum (hsingle d hd k)
      _ = _ := by
        rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        congr 1
        simp [Finset.sum_const, div_eq_mul_inv] <;> ring
  have hsum (d : ℝ) (hd : 0 < d) : (∑' k, μ (bad d k)) ≠ ⊤ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hAspect
    let f (k : ℕ) : ℝ := if k < N then 1 else 0
    let g (k : ℕ) : ℝ := (60 * K / d^4) * (1 / 2 : ℝ)^k
    have hf : Summable f := by
      apply summable_of_finite_support
      refine (Finset.finite_toSet (Finset.range N)).subset ?_
      intro k hk
      change f k ≠ 0 at hk
      by_cases h : k < N
      · simpa using h
      · exact (hk (by simp [f, h])).elim
    have hg : Summable g :=
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    have hle (k : ℕ) : μ (bad d k) ≤ ENNReal.ofReal (f k + g k) := by
      by_cases hk : k < N
      · have hgn : 0 ≤ g k := by dsimp [g]; positivity
        refine prob_le_one.trans ?_
        have h : (1 : ℝ) ≤ f k + g k := by simp [f, hk, hgn]
        simpa using ENNReal.ofReal_le_ofReal h
      · have hnr : 0 < (n k : ℝ) := by exact_mod_cast hnPos k
        have hgrowth : (2 : ℝ)^k ≤ (n k : ℝ) := by exact_mod_cast hnGrowth k
        refine (hunion d hd k).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [show f k = 0 by simp [f, hk], zero_add]
        calc
          60 * (p k : ℝ) / (d^4 * (n k : ℝ)^2) ≤
              60 * (K * (n k : ℝ)) / (d^4 * (n k : ℝ)^2) := by
            gcongr
            exact hN k (by omega)
          _ = 60 * K / (d^4 * (n k : ℝ)) := by field_simp
          _ ≤ 60 * K / (d^4 * (2 : ℝ)^k) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
          _ = g k := by
            dsimp [g]
            rw [one_div_pow]
            field_simp
    intro heq
    have hdom := ENNReal.tsum_le_tsum hle
    rw [heq] at hdom
    exact (hf.add hg).tsum_ofReal_ne_top (top_unique hdom)
  have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      ∀ᶠ k : ℕ in atTop, ω ∉ bad (1 / ((m : ℝ) + 1)) k := by
    refine ae_all_iff.mpr ?_
    intro m
    exact ae_eventually_notMem (hsum _ (by positivity))
  filter_upwards [hall] with ω hω
  have hbounds (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      dist (⨆ j : Fin (p k), R k j ω) 1 < ε ∧
      dist (⨅ j : Fin (p k), R k j ω) 1 < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let d : ℝ := 1 / ((m : ℝ) + 1)
    filter_upwards [hω m] with k hk
    have hcol (j : Fin (p k)) : |R k j ω - 1| ≤ d :=
      le_of_not_gt (fun h => hk ⟨j, h⟩)
    have hlo (j : Fin (p k)) : 1 - d ≤ R k j ω := by
      have h := (abs_le.mp (hcol j)).1
      linarith
    have hhi (j : Fin (p k)) : R k j ω ≤ 1 + d := by
      have h := (abs_le.mp (hcol j)).2
      linarith
    let j₀ : Fin (p k) := ⟨0, hpPos k⟩
    letI : Nonempty (Fin (p k)) := ⟨j₀⟩
    have hs₁ : 1 - d ≤ ⨆ j : Fin (p k), R k j ω :=
      (hlo j₀).trans (le_ciSup (Finite.bddAbove_range (fun j : Fin (p k) => R k j ω)) j₀)
    have hs₂ : (⨆ j : Fin (p k), R k j ω) ≤ 1 + d := ciSup_le hhi
    have hi₁ : 1 - d ≤ ⨅ j : Fin (p k), R k j ω := le_ciInf hlo
    have hi₂ : (⨅ j : Fin (p k), R k j ω) ≤ 1 + d :=
      (ciInf_le (Finite.bddBelow_range (fun j : Fin (p k) => R k j ω)) j₀).trans (hhi j₀)
    change d < ε at hm
    constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun ε hε => (hbounds ε hε).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun ε hε => (hbounds ε hε).mono fun _ h => h.2⟩
  /- @proof-region region.target-node.session.8b1c79fd93f35a8d end -/

end

end Statlib.Imported

