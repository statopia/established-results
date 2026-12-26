import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem independent_centered_sum_square_bound_c98caf26 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ : 0 < δ)
    (g : ℝ → ℝ) (hg : Measurable g)
    (A : ℝ) (hA : 0 ≤ A)
    (hg2_integrable : ∀ i : ℕ,
      Integrable (fun ω : Ω => (g (X i ω)) ^ 2) μ)
    (hg2_bound : ∀ i : ℕ,
      ∫ ω : Ω, (g (X i ω)) ^ 2 ∂μ ≤ A),
    Integrable
      (fun ω : Ω =>
        (((n : ℝ) * δ)⁻¹ *
          Finset.sum (Finset.range n)
            (fun i : ℕ => g (X i ω) - ∫ ω' : Ω, g (X i ω') ∂μ)) ^ 2) μ ∧
    ∫ ω : Ω,
      (((n : ℝ) * δ)⁻¹ *
        Finset.sum (Finset.range n)
          (fun i : ℕ => g (X i ω) - ∫ ω' : Ω, g (X i ω') ∂μ)) ^ 2 ∂μ
      ≤ A / ((n : ℝ) * δ ^ 2) := by
  /- @proof-region region.target-node.session.a78dc43f01435c6d begin -/
  intro Ω _ μ _ X hX_meas hX_indep n hn δ hδ g hg_meas A hA hg2_integrable hg2_bound
  let m : ℕ → ℝ := fun i => ∫ ω' : Ω, g (X i ω') ∂μ
  let Y : ℕ → Ω → ℝ := fun i ω => g (X i ω) - m i
  let s : Finset ℕ := Finset.range n
  let c : ℝ := ((n : ℝ) * δ)⁻¹
  have hgX_meas : ∀ i, Measurable (fun ω : Ω => g (X i ω)) :=
    fun i => hg_meas.comp (hX_meas i)
  have hg_int : ∀ i, Integrable (fun ω : Ω => g (X i ω)) μ := by
    intro i
    have hconst : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const (1 : ℝ)
    have hdom : Integrable (fun ω : Ω => 1 + (g (X i ω)) ^ 2) μ :=
      hconst.add (hg2_integrable i)
    refine Integrable.mono' hdom (hgX_meas i).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (g (X i ω)) ^ 2 := sq_nonneg _
    have habs : 0 ≤ |g (X i ω)| := abs_nonneg _
    nlinarith [sq_nonneg (|g (X i ω)| - 1), sq_abs (g (X i ω))]
  have hY_meas : ∀ i, Measurable (Y i) := by
    intro i
    exact (hgX_meas i).sub measurable_const
  have hY_int : ∀ i, Integrable (Y i) μ := by
    intro i
    exact (hg_int i).sub (integrable_const (m i))
  have hY_sq_int : ∀ i, Integrable (fun ω => (Y i ω) ^ 2) μ := by
    intro i
    have hlin : Integrable (fun ω : Ω => (2 * m i) * g (X i ω)) μ :=
      (hg_int i).const_mul (2 * m i)
    have hpoly : Integrable (fun ω : Ω =>
        (g (X i ω)) ^ 2 - (2 * m i) * g (X i ω) + (m i) ^ 2) μ :=
      ((hg2_integrable i).sub hlin).add (integrable_const (m i ^ 2))
    have hfun : (fun ω : Ω => (Y i ω) ^ 2) =
        fun ω : Ω => (g (X i ω)) ^ 2 - (2 * m i) * g (X i ω) + (m i) ^ 2 := by
      funext ω
      simp only [Y]
      ring
    rw [hfun]
    exact hpoly
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    have hconst : Integrable (fun _ : Ω => m i) μ := integrable_const (m i)
    calc
      ∫ ω, Y i ω ∂μ = ∫ ω, (g (X i ω) - m i) ∂μ := by rfl
      _ = (∫ ω, g (X i ω) ∂μ) - ∫ ω, m i ∂μ :=
        integral_sub (hg_int i) hconst
      _ = m i - m i := by
        simp [MeasureTheory.integral_const, m]
      _ = 0 := sub_self _
  have hprod_int : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ := by
    intro i j
    have hdom : Integrable (fun ω : Ω => (Y i ω) ^ 2 + (Y j ω) ^ 2) μ :=
      (hY_sq_int i).add (hY_sq_int j)
    refine Integrable.mono' hdom (((hY_meas i).mul (hY_meas j)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : 2 * |Y i ω| * |Y j ω| ≤ |Y i ω| ^ 2 + |Y j ω| ^ 2 := by
      nlinarith [sq_nonneg (|Y i ω| - |Y j ω|)]
    have h2 : |Y i ω| ^ 2 = (Y i ω) ^ 2 := sq_abs _
    have h3 : |Y j ω| ^ 2 = (Y j ω) ^ 2 := sq_abs _
    have h4 : 0 ≤ |Y i ω| * |Y j ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hcross_zero : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂μ = 0 := by
    intro i j hij
    have hpair : (Y i) ⟂ᵢ[μ] (Y j) := by
      have hXpair : X i ⟂ᵢ[μ] X j := hX_indep.indepFun hij
      have hmeas_i : Measurable (fun t : ℝ => g t - m i) := hg_meas.sub measurable_const
      have hmeas_j : Measurable (fun t : ℝ => g t - m j) := hg_meas.sub measurable_const
      exact hXpair.comp hmeas_i hmeas_j
    have hint := IndepFun.integral_mul_eq_mul_integral hpair
      ((hY_meas i).aestronglyMeasurable) ((hY_meas j).aestronglyMeasurable)
    change ∫ ω, (Y i * Y j) ω ∂μ = 0
    rw [hint, hY_mean i, hY_mean j, mul_zero]
  have hY_sq_le : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ A := by
    intro i
    have hlin_int : Integrable (fun ω : Ω => 2 * m i * Y i ω) μ :=
      (hY_int i).const_mul (2 * m i)
    have hid : (fun ω : Ω => (Y i ω) ^ 2 + 2 * m i * Y i ω) =
        fun ω : Ω => (g (X i ω)) ^ 2 - (m i) ^ 2 := by
      funext ω
      simp only [Y]
      ring
    calc
      ∫ ω, (Y i ω) ^ 2 ∂μ
          = ∫ ω, ((Y i ω) ^ 2 + 2 * m i * Y i ω) ∂μ := by
              rw [integral_add (hY_sq_int i) hlin_int]
              rw [integral_const_mul, hY_mean i]
              ring
      _ = ∫ ω, ((g (X i ω)) ^ 2 - (m i) ^ 2) ∂μ := by
              rw [hid]
      _ = (∫ ω, (g (X i ω)) ^ 2 ∂μ) - (m i) ^ 2 := by
              rw [integral_sub (hg2_integrable i) (integrable_const ((m i) ^ 2))]
              simp [MeasureTheory.integral_const]
      _ ≤ A := by
              have hbound := hg2_bound i
              nlinarith [sq_nonneg (m i)]
  have hS_expand : (fun ω : Ω => (∑ i ∈ s, Y i ω) ^ 2) =
      fun ω : Ω => ∑ i ∈ s, ∑ j ∈ s, Y i ω * Y j ω := by
    funext ω
    rw [pow_two, Finset.sum_mul_sum]
  have hS_sq_int : Integrable (fun ω => (∑ i ∈ s, Y i ω) ^ 2) μ := by
    rw [hS_expand]
    exact integrable_finset_sum s (fun i _ =>
      integrable_finset_sum s (fun j _ => hprod_int i j))
  have hS_sq_integral : ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ := by
    rw [hS_expand]
    rw [integral_finset_sum s (fun i _ =>
      integrable_finset_sum s (fun j _ => hprod_int i j))]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [integral_finset_sum s (fun j _ => hprod_int i j)]
    rw [Finset.sum_eq_single i]
    · have hdiag : (fun ω : Ω => Y i ω * Y i ω) = fun ω : Ω => (Y i ω) ^ 2 := by
        funext ω
        ring
      rw [hdiag]
    · intro j hj hji
      exact hcross_zero i j (Ne.symm hji)
    · intro hi_not
      exact (hi_not hi).elim
  have hS_bound : ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ ≤ (n : ℝ) * A := by
    rw [hS_sq_integral]
    calc
      ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ ∑ i ∈ s, A :=
        Finset.sum_le_sum (fun i hi => hY_sq_le i)
      _ = (n : ℝ) * A := by
        change ∑ i ∈ Finset.range n, A = (n : ℝ) * A
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_scaled_int : Integrable (fun ω => (c * ∑ i ∈ s, Y i ω) ^ 2) μ := by
    have hfun : (fun ω : Ω => (c * ∑ i ∈ s, Y i ω) ^ 2) =
        fun ω : Ω => c ^ 2 * (∑ i ∈ s, Y i ω) ^ 2 := by
      funext ω
      ring
    rw [hfun]
    exact hS_sq_int.const_mul (c ^ 2)
  have h_scaled_bound : ∫ ω, (c * ∑ i ∈ s, Y i ω) ^ 2 ∂μ ≤ A / ((n : ℝ) * δ ^ 2) := by
    have hnR : (n : ℝ) ≠ 0 := by
      have hnpos : (0 : ℝ) < n := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      exact ne_of_gt hnpos
    calc
      ∫ ω, (c * ∑ i ∈ s, Y i ω) ^ 2 ∂μ
          = c ^ 2 * ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ := by
              have hfun : (fun ω : Ω => (c * ∑ i ∈ s, Y i ω) ^ 2) =
                  fun ω : Ω => c ^ 2 * (∑ i ∈ s, Y i ω) ^ 2 := by
                funext ω
                ring
              rw [hfun, integral_const_mul]
      _ ≤ c ^ 2 * ((n : ℝ) * A) :=
              mul_le_mul_of_nonneg_left hS_bound (sq_nonneg c)
      _ = A / ((n : ℝ) * δ ^ 2) := by
              simp only [c]
              field_simp [hnR, hδ.ne']
  exact ⟨h_scaled_int, h_scaled_bound⟩
  /- @proof-region region.target-node.session.a78dc43f01435c6d end -/

end Statlib.Imported

