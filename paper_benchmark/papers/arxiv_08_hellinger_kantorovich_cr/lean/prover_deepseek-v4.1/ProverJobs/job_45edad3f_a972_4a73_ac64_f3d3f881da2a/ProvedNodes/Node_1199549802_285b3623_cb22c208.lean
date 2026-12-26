import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_216178573_e7f665a0_ab1ba0eb
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2994789030_9f51714d_72128f92

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a


open MeasureTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weighted_energy_convergence_of_cutoff_products_285b3623 : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g)
    (hgint : Integrable (fun x : DataSpace d =>
      lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ)
    (χ : ℕ → DataSpace d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hχ : ∀ n : ℕ,
      SmoothCompactSupport (χ n) ∧
      (∀ x : DataSpace d, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ x : DataSpace d,
        Real.sqrt (euclidNormSq x) ≤ (n : ℝ) + 1 → χ n x = 1) ∧
      (∀ x : DataSpace d,
        2 * ((n : ℝ) + 1) ≤ Real.sqrt (euclidNormSq x) → χ n x = 0) ∧
      (∀ x : DataSpace d, gradSq (χ n) x ≤ C))
    (hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x),
    Tendsto (fun n : ℕ => ∫ x : DataSpace d,
      lam * ((χ n x * g x) - g x) ^ 2 +
      (1 - lam) * gradSq (fun y : DataSpace d => χ n y * g y - g y) x ∂μ)
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.6d1b113024097a71 begin -/
  intro d lam hlam0 hlam1 μ hμ hac g hg hgint χ C hC hχ hdiff
  let E : DataSpace d → ℝ := fun x =>
    lam * (g x) ^ 2 + (1 - lam) * gradSq g x
  have hE_int : Integrable E μ := hgint
  have hgrad_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
    intro f x
    unfold gradSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv f x a))
  have hE_nonneg : ∀ x, 0 ≤ E x := by
    intro x
    have h1 : 0 ≤ lam * (g x) ^ 2 := mul_nonneg hlam0.le (sq_nonneg _)
    have h2 : 0 ≤ (1 - lam) * gradSq g x :=
      mul_nonneg (sub_nonneg.mpr hlam1) (hgrad_nonneg g x)
    dsimp [E]
    linarith
  have hg_cont : Continuous g := hg.continuous
  have hg2_meas : AEStronglyMeasurable (fun x : DataSpace d => (g x) ^ 2) μ :=
    (hg_cont.pow 2).aestronglyMeasurable
  have hE_tail_nonneg : ∀ x, 0 ≤ (1 - lam) * gradSq g x := by
    intro x
    exact mul_nonneg (sub_nonneg.mpr hlam1) (hgrad_nonneg g x)
  have hg2_le_maj : ∀ x, (g x) ^ 2 ≤ (1 / lam) * E x := by
    intro x
    have hEge : lam * (g x) ^ 2 ≤ E x := by
      dsimp [E]
      linarith [hE_tail_nonneg x]
    have hinv_nonneg : 0 ≤ (1 / lam) := by positivity
    calc
      (g x) ^ 2 = (1 / lam) * (lam * (g x) ^ 2) := by
        field_simp [ne_of_gt hlam0]
      _ ≤ (1 / lam) * E x := mul_le_mul_of_nonneg_left hEge hinv_nonneg
  have hMaj_int : Integrable (fun x : DataSpace d => (1 / lam) * E x) μ := by
    simpa [mul_comm] using hE_int.mul_const (1 / lam)
  have hg2_int : Integrable (fun x : DataSpace d => (g x) ^ 2) μ := by
    refine hMaj_int.mono' hg2_meas ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))] using hg2_le_maj x
  let F : ℕ → DataSpace d → ℝ := fun n x =>
    lam * ((χ n x * g x) - g x) ^ 2 +
    (1 - lam) * gradSq (fun y : DataSpace d => χ n y * g y - g y) x
  let B : DataSpace d → ℝ := fun x => 3 * E x + (2 * C) * (g x) ^ 2
  have hB_int : Integrable B μ := by
    dsimp [B]
    exact (hE_int.const_mul 3).add (hg2_int.const_mul (2 * C))
  have hgradSq_meas : ∀ f : DataSpace d → ℝ, Measurable (gradSq f) := by
    intro f
    unfold gradSq
    have hp : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv f x a) := by
      intro a
      unfold pderiv
      exact measurable_fderiv_apply_const ℝ f (Pi.single a (1 : ℝ))
    refine Finset.measurable_sum Finset.univ ?_
    intro a _
    simpa [sq] using (hp a).mul (hp a)
  have hχ_cont : ∀ n, Continuous (χ n) := fun n => ((hχ n).1).1.continuous
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    have hχn_cont : Continuous (χ n) := hχ_cont n
    have hdiff_cont : Continuous (fun x : DataSpace d => χ n x * g x - g x) :=
      (hχn_cont.mul hg_cont).sub hg_cont
    have hdiff_sq_meas : Measurable (fun x : DataSpace d =>
        (χ n x * g x - g x) ^ 2) := by
      simpa [sq] using hdiff_cont.measurable.mul hdiff_cont.measurable
    have hterm1 : Measurable (fun x : DataSpace d =>
        lam * ((χ n x * g x - g x) ^ 2)) :=
      measurable_const.mul hdiff_sq_meas
    have hterm2 : Measurable (fun x : DataSpace d =>
        (1 - lam) * gradSq (fun y : DataSpace d => χ n y * g y - g y) x) :=
      measurable_const.mul (hgradSq_meas _)
    exact Measurable.aestronglyMeasurable (hterm1.add hterm2)
  have hχ_bounds : ∀ (n : ℕ) (x : DataSpace d), 0 ≤ χ n x ∧ χ n x ≤ 1 :=
    fun n x => (hχ n).2.1 x
  have hχ_sq_le_one : ∀ (n : ℕ) (x : DataSpace d), (χ n x - 1) ^ 2 ≤ 1 := by
    intro n x
    have h0 : 0 ≤ χ n x := (hχ_bounds n x).1
    have h1 : χ n x ≤ 1 := (hχ_bounds n x).2
    have hprod : 0 ≤ χ n x * (1 - χ n x) :=
      mul_nonneg h0 (sub_nonneg.mpr h1)
    nlinarith [hprod, h0]
  have hdiff_sq_le : ∀ (n : ℕ) (x : DataSpace d),
      (χ n x * g x - g x) ^ 2 ≤ (g x) ^ 2 := by
    intro n x
    calc
      (χ n x * g x - g x) ^ 2 = (χ n x - 1) ^ 2 * (g x) ^ 2 := by ring
      _ ≤ 1 * (g x) ^ 2 :=
        mul_le_mul_of_nonneg_right (hχ_sq_le_one n x) (sq_nonneg (g x))
      _ = (g x) ^ 2 := one_mul _
  have hgrad_diff_bound : ∀ (n : ℕ) (x : DataSpace d),
      DifferentiableAt ℝ g x →
      gradSq (fun y : DataSpace d => χ n y * g y - g y) x ≤
        2 * gradSq g x + 2 * C * (g x) ^ 2 := by
    intro n x hgx
    have hχ_diff : Differentiable ℝ (χ n) :=
      ((hχ n).1).1.differentiable (by simp)
    have hχx : DifferentiableAt ℝ (χ n) x := hχ_diff.differentiableAt
    have hprod_diff : DifferentiableAt ℝ (fun y : DataSpace d => χ n y * g y) x :=
      hχx.mul hgx
    let U : Fin d → ℝ := fun a => (χ n x - 1) * pderiv g x a
    let V : Fin d → ℝ := fun a => g x * pderiv (χ n) x a
    have hderiv_eq : ∀ a : Fin d,
        pderiv (fun y : DataSpace d => χ n y * g y - g y) x a =
          U a + V a := by
      intro a
      have hfdsub : fderiv ℝ (fun y : DataSpace d => χ n y * g y - g y) x =
          fderiv ℝ (fun y : DataSpace d => χ n y * g y) x - fderiv ℝ g x :=
        fderiv_sub hprod_diff hgx
      have hfdmul : fderiv ℝ (fun y : DataSpace d => χ n y * g y) x =
          χ n x • fderiv ℝ g x + g x • fderiv ℝ (χ n) x :=
        fderiv_mul hχx hgx
      dsimp [U, V, pderiv]
      rw [hfdsub, hfdmul]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hquad : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
      intro u v
      nlinarith [sq_nonneg (u - v)]
    have hsum1 :
        (∑ a : Fin d, (U a) ^ 2) = (χ n x - 1) ^ 2 * gradSq g x := by
      dsimp [U]
      unfold gradSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      ring
    have hsum2 :
        (∑ a : Fin d, (V a) ^ 2) = (g x) ^ 2 * gradSq (χ n) x := by
      dsimp [V]
      unfold gradSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      ring
    have hsum1_le : (∑ a : Fin d, (U a) ^ 2) ≤ gradSq g x := by
      calc
        (∑ a : Fin d, (U a) ^ 2) = (χ n x - 1) ^ 2 * gradSq g x := hsum1
        _ ≤ 1 * gradSq g x :=
          mul_le_mul_of_nonneg_right (hχ_sq_le_one n x) (hgrad_nonneg g x)
        _ = gradSq g x := one_mul _
    have hsum2_le : (∑ a : Fin d, (V a) ^ 2) ≤ C * (g x) ^ 2 := by
      calc
        (∑ a : Fin d, (V a) ^ 2) = (g x) ^ 2 * gradSq (χ n) x := hsum2
        _ ≤ (g x) ^ 2 * C :=
          mul_le_mul_of_nonneg_left ((hχ n).2.2.2.2 x) (sq_nonneg (g x))
        _ = C * (g x) ^ 2 := by ring
    have hstep :
        gradSq (fun y : DataSpace d => χ n y * g y - g y) x ≤
          2 * (∑ a : Fin d, (U a) ^ 2) + 2 * (∑ a : Fin d, (V a) ^ 2) := by
      calc
        gradSq (fun y : DataSpace d => χ n y * g y - g y) x =
            ∑ a : Fin d, (U a + V a) ^ 2 := by
          unfold gradSq
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [hderiv_eq a]
        _ ≤ ∑ a : Fin d, (2 * (U a) ^ 2 + 2 * (V a) ^ 2) := by
          refine Finset.sum_le_sum ?_
          intro a _
          exact hquad (U a) (V a)
        _ = 2 * (∑ a : Fin d, (U a) ^ 2) + 2 * (∑ a : Fin d, (V a) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    calc
      gradSq (fun y : DataSpace d => χ n y * g y - g y) x
          ≤ 2 * (∑ a : Fin d, (U a) ^ 2) + 2 * (∑ a : Fin d, (V a) ^ 2) := hstep
      _ ≤ 2 * gradSq g x + 2 * C * (g x) ^ 2 := by
        have hA : 2 * (∑ a : Fin d, (U a) ^ 2) ≤ 2 * gradSq g x :=
          mul_le_mul_of_nonneg_left hsum1_le (by norm_num)
        have hB : 2 * (∑ a : Fin d, (V a) ^ 2) ≤ 2 * (C * (g x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum2_le (by norm_num)
        linarith
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B x := by
    intro n
    filter_upwards [hdiff] with x hgx
    have hgrad_bd := hgrad_diff_bound n x hgx
    have hsq_bd := hdiff_sq_le n x
    have hF_nonneg : 0 ≤ F n x := by
      dsimp [F]
      have h1 : 0 ≤ lam * ((χ n x * g x - g x) ^ 2) :=
        mul_nonneg hlam0.le (sq_nonneg _)
      have h2 : 0 ≤ (1 - lam) *
          gradSq (fun y : DataSpace d => χ n y * g y - g y) x :=
        mul_nonneg (sub_nonneg.mpr hlam1) (hgrad_nonneg _ x)
      linarith
    have hmul_sq : lam * ((χ n x * g x - g x) ^ 2) ≤ lam * (g x) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_bd hlam0.le
    have hmul_grad :
        (1 - lam) * gradSq (fun y : DataSpace d => χ n y * g y - g y) x ≤
          (1 - lam) * (2 * gradSq g x + 2 * C * (g x) ^ 2) :=
      mul_le_mul_of_nonneg_left hgrad_bd (sub_nonneg.mpr hlam1)
    have hF_upper :
        F n x ≤ lam * (g x) ^ 2 +
          (1 - lam) * (2 * gradSq g x + 2 * C * (g x) ^ 2) := by
      dsimp [F]
      linarith
    have hnonneg_diff :
        0 ≤ 2 * lam * (g x) ^ 2 + (1 - lam) * gradSq g x +
          2 * lam * C * (g x) ^ 2 := by
      have h1 : 0 ≤ 2 * lam * (g x) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hlam0.le) (sq_nonneg (g x))
      have h2 : 0 ≤ (1 - lam) * gradSq g x := hE_tail_nonneg x
      have h3 : 0 ≤ 2 * lam * C * (g x) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam0.le) hC)
          (sq_nonneg (g x))
      linarith
    have hUpper_le_B :
        lam * (g x) ^ 2 +
          (1 - lam) * (2 * gradSq g x + 2 * C * (g x) ^ 2) ≤ B x := by
      have heq :
          lam * (g x) ^ 2 +
              (1 - lam) * (2 * gradSq g x + 2 * C * (g x) ^ 2) =
            B x - (2 * lam * (g x) ^ 2 + (1 - lam) * gradSq g x +
              2 * lam * C * (g x) ^ 2) := by
        dsimp [B, E]
        ring
      rw [heq]
      linarith
    have hF_le_B : F n x ≤ B x := le_trans hF_upper hUpper_le_B
    simpa [Real.norm_eq_abs, abs_of_nonneg hF_nonneg] using hF_le_B
  have hsqrt_cont : Continuous (fun x : DataSpace d =>
      Real.sqrt (euclidNormSq x)) := by
    apply Continuous.sqrt
    unfold euclidNormSq
    continuity
  have hF_tendsto_pointwise :
      ∀ᵐ x : DataSpace d ∂μ, Tendsto (fun n : ℕ => F n x) atTop (𝓝 0) := by
    filter_upwards with x
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (euclidNormSq x))
    have hev_zero : ∀ᶠ n : ℕ in atTop, F n x = 0 := by
      refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
      intro n hn
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hr_lt : Real.sqrt (euclidNormSq x) < (n : ℝ) + 1 := by
        linarith
      have hopen : IsOpen {y : DataSpace d |
          Real.sqrt (euclidNormSq y) < (n : ℝ) + 1} :=
        isOpen_lt hsqrt_cont continuous_const
      have hevnear : ∀ᶠ y in 𝓝 x,
          Real.sqrt (euclidNormSq y) < (n : ℝ) + 1 :=
        hopen.mem_nhds hr_lt
      have heq0 : (fun y : DataSpace d => χ n y * g y - g y) =ᶠ[𝓝 x]
          (fun _ : DataSpace d => (0 : ℝ)) := by
        filter_upwards [hevnear] with y hy
        have hchi1 : χ n y = 1 := (hχ n).2.2.1 y (le_of_lt hy)
        simp [hchi1]
      have hfd0 : fderiv ℝ (fun y : DataSpace d => χ n y * g y - g y) x = 0 := by
        simpa using heq0.fderiv_eq
      have hgrad0 :
          gradSq (fun y : DataSpace d => χ n y * g y - g y) x = 0 := by
        unfold gradSq
        simp [pderiv, hfd0]
      have hval0 : χ n x * g x - g x = 0 := by
        have hchi1 : χ n x = 1 :=
          (hχ n).2.2.1 x (le_of_lt hr_lt)
        simp [hchi1]
      dsimp [F]
      simp [hval0, hgrad0]
    exact tendsto_nhds_of_eventually_eq hev_zero
  have hlim : Tendsto (fun n : ℕ => ∫ x : DataSpace d, F n x ∂μ) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ) (F := F) (f := fun _ : DataSpace d => (0 : ℝ)) B
      hF_meas hB_int hF_bound hF_tendsto_pointwise
    simpa using h
  simpa [F] using hlim
  /- @proof-region region.target-node.session.6d1b113024097a71 end -/

end Statlib.Imported

