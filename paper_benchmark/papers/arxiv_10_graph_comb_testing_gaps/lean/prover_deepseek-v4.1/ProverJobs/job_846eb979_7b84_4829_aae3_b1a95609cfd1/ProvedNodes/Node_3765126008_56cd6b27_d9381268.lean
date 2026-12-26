import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_595241445_8698d682_6816331c
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_103826e30030eda123b2
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1



open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem l2_convergence_mixture_likelihood_56cd6b27 : ∀ (k : ℕ → ℕ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (μ : ℕ → ℝ)
    (hμ_pos : ∀ m, 0 < μ m)
    (hμ_ll : PolyLL μ (muStat k)),
    Tendsto (fun m : ℕ => ∫ y : Edge m → ℝ,
        (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m))
      atTop (𝓝 (1 : ℝ)) := by
  /- @proof-region region.target-node.session.daccf1736ec93e95 begin -/
  intro k hk_poly hk_le μ hμ_pos hμ_ll
  classical
  rcases hk_poly with ⟨α, hα, c₀, hc₀, hk_lower⟩
  rcases hμ_ll with ⟨c, hc, C, hC, hμ_bound⟩
  have hm_cast_top : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hmpow_top : Tendsto (fun m : ℕ => (m : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hm_cast_top
  have hk_ge_two : ∀ᶠ m in atTop, 2 ≤ k m := by
    have hbig : ∀ᶠ m : ℕ in atTop, (2 : ℝ) / c₀ ≤ (m : ℝ) ^ α :=
      hmpow_top.eventually_ge_atTop ((2 : ℝ) / c₀)
    filter_upwards [hk_lower, hbig] with m hmlow hmbig
    have h2real : (2 : ℝ) ≤ (k m : ℝ) := by
      calc
        (2 : ℝ) = c₀ * ((2 : ℝ) / c₀) := by
          field_simp [ne_of_gt hc₀]
        _ ≤ c₀ * (m : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left hmbig (le_of_lt hc₀)
        _ ≤ (k m : ℝ) := hmlow
    exact_mod_cast h2real
  have hkm_event : ∀ᶠ m in atTop, 2 ≤ k m ∧ k m ≤ m := by
    filter_upwards [hk_ge_two, hk_le] with m h2 hle
    exact ⟨h2, hle⟩
  have hpow_inv_zero :
      Tendsto (fun m : ℕ => ((m : ℝ) ^ c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hc).comp hm_cast_top)
  have hmrpow_neg_zero :
      Tendsto (fun m : ℕ => (m : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa [Real.rpow_neg] using hpow_inv_zero
  let A : ℕ → ℝ := fun m => C * (m : ℝ) ^ (-c)
  have hA_zero : Tendsto A atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul
      hmrpow_neg_zero
    simpa [A] using h
  let A2 : ℕ → ℝ := fun m => (A m) ^ 2
  have hA2_zero : Tendsto A2 atTop (𝓝 0) := by
    have h := hA_zero.pow 2
    simpa [A2] using h
  have hA2_lt_one : ∀ᶠ m in atTop, A2 m < 1 :=
    (tendsto_order.mp hA2_zero).2 1 zero_lt_one
  have hbound_event : ∀ᶠ m in atTop,
      (μ m) ^ 2 * (k m : ℝ) ≤ A2 m ∧
        ((k m : ℝ) ^ 4 * (μ m) ^ 2) / (m : ℝ) ^ 2 ≤ A2 m := by
    filter_upwards [hkm_event, hμ_bound] with m hkm hmub
    have hkpos_nat : 0 < k m := by omega
    have hmpos_nat : 0 < m := by omega
    have hkpos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkpos_nat
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    let a : ℝ := C * (m : ℝ) ^ (-c)
    have hapos : 0 < a := by
      dsimp [a]
      exact mul_pos hC (Real.rpow_pos_of_pos hmpos (-c))
    have hmin1 : muStat k m ≤ Real.sqrt (1 / (k m : ℝ)) := by
      simpa [muStat] using
        min_le_left (Real.sqrt (1 / (k m : ℝ))) ((m : ℝ) / (k m : ℝ) ^ 2)
    have hmin2 : muStat k m ≤ (m : ℝ) / (k m : ℝ) ^ 2 := by
      simpa [muStat] using
        min_le_right (Real.sqrt (1 / (k m : ℝ))) ((m : ℝ) / (k m : ℝ) ^ 2)
    have hμ_nonneg : 0 ≤ μ m := le_of_lt (hμ_pos m)
    change μ m ≤ a * muStat k m at hmub
    have hμ_le1 : μ m ≤ a * Real.sqrt (1 / (k m : ℝ)) :=
      le_trans hmub (mul_le_mul_of_nonneg_left hmin1 (le_of_lt hapos))
    have hμsq1 : (μ m) ^ 2 ≤ (a * Real.sqrt (1 / (k m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hμ_nonneg hμ_le1 2
    have hsqrt_sq : (Real.sqrt (1 / (k m : ℝ))) ^ 2 = 1 / (k m : ℝ) := by
      rw [Real.sq_sqrt]
      positivity
    have hμsq1' : (μ m) ^ 2 ≤ a ^ 2 * (1 / (k m : ℝ)) := by
      calc
        (μ m) ^ 2 ≤ (a * Real.sqrt (1 / (k m : ℝ))) ^ 2 := hμsq1
        _ = a ^ 2 * (Real.sqrt (1 / (k m : ℝ))) ^ 2 := by ring
        _ = a ^ 2 * (1 / (k m : ℝ)) := by rw [hsqrt_sq]
    have hfirst : (μ m) ^ 2 * (k m : ℝ) ≤ A2 m := by
      calc
        (μ m) ^ 2 * (k m : ℝ) ≤
            (a ^ 2 * (1 / (k m : ℝ))) * (k m : ℝ) :=
          mul_le_mul_of_nonneg_right hμsq1' (Nat.cast_nonneg _)
        _ = a ^ 2 := by field_simp [ne_of_gt hkpos]
        _ = A2 m := by rfl
    have hμ_le2 : μ m ≤ a * ((m : ℝ) / (k m : ℝ) ^ 2) :=
      le_trans hmub (mul_le_mul_of_nonneg_left hmin2 (le_of_lt hapos))
    have hμsq2 : (μ m) ^ 2 ≤ (a * ((m : ℝ) / (k m : ℝ) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hμ_nonneg hμ_le2 2
    have hμsq2' : (μ m) ^ 2 ≤ a ^ 2 * ((m : ℝ) / (k m : ℝ) ^ 2) ^ 2 := by
      calc
        (μ m) ^ 2 ≤ (a * ((m : ℝ) / (k m : ℝ) ^ 2)) ^ 2 := hμsq2
        _ = a ^ 2 * ((m : ℝ) / (k m : ℝ) ^ 2) ^ 2 := by ring
    have hsecond :
        ((k m : ℝ) ^ 4 * (μ m) ^ 2) / (m : ℝ) ^ 2 ≤ A2 m := by
      calc
        ((k m : ℝ) ^ 4 * (μ m) ^ 2) / (m : ℝ) ^ 2 =
            ((k m : ℝ) ^ 4 / (m : ℝ) ^ 2) * (μ m) ^ 2 := by ring
        _ ≤ ((k m : ℝ) ^ 4 / (m : ℝ) ^ 2) *
              (a ^ 2 * ((m : ℝ) / (k m : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hμsq2' (by positivity)
        _ = a ^ 2 := by
          field_simp [ne_of_gt hkpos, ne_of_gt hmpos]
        _ = A2 m := by rfl
    exact ⟨hfirst, hsecond⟩
  let F : ℕ → ℝ := fun m =>
    ∫ y : Edge m → ℝ, (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)
  have hlower_event : ∀ᶠ m in atTop, (1 : ℝ) ≤ F m := by
    filter_upwards [hkm_event] with m hkm
    rcases clique_likelihood_kernel_146f2b35 m (k m) hkm.2 (μ m) with
      ⟨_, _, _, _, hmean, hmem, _⟩
    haveI : IsProbabilityMeasure (nullMeasure m) := by
      unfold nullMeasure
      infer_instance
    have hint1 : Integrable
        (fun y : Edge m → ℝ => likelihoodRatio m (k m) (μ m) y)
        (nullMeasure m) :=
      hmem.integrable (by norm_num)
    have hint2 : Integrable
        (fun y : Edge m → ℝ => (likelihoodRatio m (k m) (μ m) y) ^ 2)
        (nullMeasure m) :=
      hmem.integrable_sq
    have hint_lin : Integrable
        (fun y : Edge m → ℝ => (2 : ℝ) * likelihoodRatio m (k m) (μ m) y)
        (nullMeasure m) :=
      hint1.const_mul 2
    have hint_const : Integrable (fun _ : Edge m → ℝ => (1 : ℝ)) (nullMeasure m) :=
      integrable_const 1
    have hint_poly : Integrable
        (fun y : Edge m → ℝ =>
          (likelihoodRatio m (k m) (μ m) y) ^ 2 -
            2 * likelihoodRatio m (k m) (μ m) y + 1)
        (nullMeasure m) :=
      (hint2.sub hint_lin).add hint_const
    have hint_sq : Integrable
        (fun y : Edge m → ℝ => (likelihoodRatio m (k m) (μ m) y - 1) ^ 2)
        (nullMeasure m) := by
      refine hint_poly.congr ?_
      filter_upwards with y
      ring
    have hnonneg : 0 ≤
        ∫ y : Edge m → ℝ,
          (likelihoodRatio m (k m) (μ m) y - 1) ^ 2 ∂(nullMeasure m) := by
      apply integral_nonneg
      intro y
      exact sq_nonneg _
    have hexpand :
        ∫ y : Edge m → ℝ,
            (likelihoodRatio m (k m) (μ m) y - 1) ^ 2 ∂(nullMeasure m) =
          (∫ y : Edge m → ℝ,
              (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)) -
            2 * (∫ y : Edge m → ℝ,
              likelihoodRatio m (k m) (μ m) y ∂(nullMeasure m)) + 1 := by
      have h_int_add := integral_add
        (f := fun y : Edge m → ℝ =>
          (likelihoodRatio m (k m) (μ m) y) ^ 2 -
            2 * likelihoodRatio m (k m) (μ m) y)
        (g := fun _y : Edge m → ℝ => (1 : ℝ))
        (hint2.sub hint_lin) hint_const
      have h_int_sub := integral_sub
        (f := fun y : Edge m → ℝ =>
          (likelihoodRatio m (k m) (μ m) y) ^ 2)
        (g := fun y : Edge m → ℝ =>
          2 * likelihoodRatio m (k m) (μ m) y)
        hint2 hint_lin
      have h_int_mul := integral_const_mul
        (μ := nullMeasure m)
        (r := (2 : ℝ))
        (f := fun y : Edge m → ℝ => likelihoodRatio m (k m) (μ m) y)
      calc
        (∫ y : Edge m → ℝ,
            (likelihoodRatio m (k m) (μ m) y - 1) ^ 2 ∂(nullMeasure m)) =
            ∫ y : Edge m → ℝ,
              ((likelihoodRatio m (k m) (μ m) y) ^ 2 -
                2 * likelihoodRatio m (k m) (μ m) y + 1) ∂(nullMeasure m) := by
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = (∫ y : Edge m → ℝ,
              ((likelihoodRatio m (k m) (μ m) y) ^ 2 -
                2 * likelihoodRatio m (k m) (μ m) y) ∂(nullMeasure m)) +
              ∫ _y : Edge m → ℝ, (1 : ℝ) ∂(nullMeasure m) := h_int_add
        _ = ((∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)) -
              ∫ y : Edge m → ℝ,
                2 * likelihoodRatio m (k m) (μ m) y ∂(nullMeasure m)) +
              ∫ _y : Edge m → ℝ, (1 : ℝ) ∂(nullMeasure m) :=
          congrArg (fun z => z + ∫ _y : Edge m → ℝ, (1 : ℝ) ∂(nullMeasure m)) h_int_sub
        _ = ((∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)) -
              2 * (∫ y : Edge m → ℝ,
                likelihoodRatio m (k m) (μ m) y ∂(nullMeasure m))) +
              ∫ _y : Edge m → ℝ, (1 : ℝ) ∂(nullMeasure m) :=
          congrArg (fun z => ((∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)) - z) +
              ∫ _y : Edge m → ℝ, (1 : ℝ) ∂(nullMeasure m)) h_int_mul
        _ = (∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)) -
              2 * (∫ y : Edge m → ℝ,
                likelihoodRatio m (k m) (μ m) y ∂(nullMeasure m)) + 1 := by
          simp
    have hge : (1 : ℝ) ≤
        ∫ y : Edge m → ℝ,
          (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂(nullMeasure m) := by
      rw [hexpand, hmean] at hnonneg
      norm_num at hnonneg
      linarith
    simpa [F] using hge
  have hupper_event : ∀ᶠ m in atTop, F m ≤ Real.exp (A2 m) := by
    filter_upwards [hkm_event, hbound_event, hA2_lt_one] with m hkm hb hlt
    have hμk : (μ m) ^ 2 * (k m : ℝ) ≤ 1 := le_trans hb.1 (le_of_lt hlt)
    have hchild := squared_mixture_integral_exponential_bound_8698d682
      m (k m) hkm.1 hkm.2 (μ m) hμk
    have hexp : Real.exp (((k m : ℝ) ^ 4 * (μ m) ^ 2) / (m : ℝ) ^ 2) ≤
        Real.exp (A2 m) := Real.exp_le_exp.mpr hb.2
    simpa [F] using le_trans hchild hexp
  have hupper_tendsto :
      Tendsto (fun m : ℕ => Real.exp (A2 m)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hA2_zero
    simpa using h
  have hdiff_lower : ∀ᶠ m in atTop, (0 : ℝ) ≤ F m - 1 := by
    filter_upwards [hlower_event] with m hm
    linarith
  have hdiff_upper : ∀ᶠ m in atTop, F m - 1 ≤ Real.exp (A2 m) - 1 := by
    filter_upwards [hupper_event] with m hm
    linarith
  have hdiff_tendsto : Tendsto (fun m : ℕ => Real.exp (A2 m) - 1) atTop (𝓝 0) := by
    simpa using hupper_tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hFsub : Tendsto (fun m : ℕ => F m - 1) atTop (𝓝 0) :=
    squeeze_zero' hdiff_lower hdiff_upper hdiff_tendsto
  have hFadd : Tendsto (fun m : ℕ => (F m - 1) + 1) atTop (𝓝 (0 + 1)) :=
    hFsub.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  simpa [sub_add_cancel] using hFadd
  /- @proof-region region.target-node.session.daccf1736ec93e95 end -/

end Statlib.Imported

