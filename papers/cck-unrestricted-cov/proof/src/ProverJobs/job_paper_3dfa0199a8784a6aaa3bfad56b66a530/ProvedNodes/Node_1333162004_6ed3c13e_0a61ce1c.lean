import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem soft_logistic_translated_derivative_6ed3c13e : ∀ {S : Type*} [MeasurableSpace S] (n : ℕ) (ell : ℝ) (hell : 0 < ell)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : S → Fin n → ℝ) (hZ : Measurable Z),
    let F : (Fin n → ℝ) → ℝ :=
      fun x => (1 + ∑ j : Fin n, Real.exp (x j / ell))⁻¹
    let w : Fin n → (Fin n → ℝ) → ℝ :=
      fun j x => F x ^ (2 : ℕ) * Real.exp (x j / ell) / ell
    let V : (Fin n → ℝ) → ℝ :=
      fun x => -(∫ s, F (x + Z s) ∂μ)
    (∀ x : Fin n → ℝ, F x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : Fin n, Continuous (w j) ∧ ∀ x : Fin n → ℝ, 0 ≤ w j x) ∧
    (∀ x : Fin n → ℝ, (∑ j : Fin n, w j x) ≤ 1 / ell) ∧
    Continuous V ∧ Differentiable ℝ V ∧
    (∀ (x : Fin n → ℝ) (j : Fin n),
      (fderiv ℝ V x) (Pi.single j (1 : ℝ)) = ∫ s, w j (x + Z s) ∂μ) := by
  /- @proof-region region.target-node.session.2036ac9695358067 begin -/
  intro S _ n ell hell μ _ Z hZ F w V
  let E := Fin n → ℝ
  let A : E → ℝ := fun x => ∑ j : Fin n, Real.exp (x j / ell)
  have hA (x : E) : 0 ≤ A x := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hD (x : E) : 0 < 1 + A x := by linarith [hA x]
  have hF (x : E) : F x ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ (1 + A x)⁻¹ ∧ (1 + A x)⁻¹ ≤ 1
    exact ⟨(inv_pos.mpr (hD x)).le, (inv_le_one₀ (hD x)).2 (by linarith [hA x])⟩
  have hcA : Continuous A := by
    dsimp [A]
    fun_prop
  have hcF : Continuous F := by
    change Continuous (fun x => (1 + A x)⁻¹)
    exact (continuous_const.add hcA).inv₀ fun x => (hD x).ne'
  have hcW (j : Fin n) : Continuous (w j) := by
    change Continuous (fun x : E => F x ^ 2 * Real.exp (x j / ell) / ell)
    fun_prop
  have hnW (j : Fin n) (x : E) : 0 ≤ w j x := by
    change 0 ≤ F x ^ 2 * Real.exp (x j / ell) / ell
    positivity
  have hsW (x : E) : (∑ j, w j x) ≤ 1 / ell := by
    change (∑ j : Fin n, F x ^ 2 * Real.exp (x j / ell) / ell) ≤ 1 / ell
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change F x ^ 2 * A x / ell ≤ 1 / ell
    apply (div_le_div_iff_of_pos_right hell).2
    calc
      F x ^ 2 * A x ≤ F x ^ 2 * (1 + A x) := by gcongr; linarith
      _ = F x := by
        change (1 + A x)⁻¹ ^ 2 * (1 + A x) = (1 + A x)⁻¹
        field_simp [(hD x).ne']
      _ ≤ 1 := (hF x).2
  let p (j : Fin n) : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let d (x : E) : E →L[ℝ] ℝ := ∑ j, w j x • p j
  have hd (x : E) : HasFDerivAt (fun y => -F y) (d x) x := by
    have he (j : Fin n) : HasFDerivAt (fun y : E => Real.exp (y j / ell))
        (Real.exp (x j / ell) • (ell⁻¹ • p j)) x := by
      have hj := ((p j).hasFDerivAt (x := x)).const_smul ell⁻¹
      have heq (y : E) : ell⁻¹ * p j y = y j / ell := by
        change ell⁻¹ * y j = y j / ell
        rw [div_eq_mul_inv, mul_comm]
      simpa only [Pi.smul_apply, smul_eq_mul, heq] using hj.exp
    have ha : HasFDerivAt A (∑ j, Real.exp (x j / ell) • (ell⁻¹ • p j)) x :=
      HasFDerivAt.fun_sum fun j _ => he j
    have hi := ((hasDerivAt_inv (hD x).ne').comp_hasFDerivAt x (ha.const_add 1)).neg
    convert hi using 1
    ext y
    simp only [d, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, smul_eq_mul, neg_mul, ← Finset.sum_neg_distrib,
      neg_neg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change F x ^ 2 * Real.exp (x j / ell) / ell * p j y = _
    change (1 + A x)⁻¹ ^ 2 * Real.exp (x j / ell) / ell * p j y = _
    rw [inv_pow]
    ring
  have hd_apply (x y : E) : d x y = ∑ j, w j x * y j := by
    simp only [d, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have hd_bound (x : E) : ‖d x‖ ≤ 1 / ell := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [hd_apply]
    calc
      ‖∑ j, w j x * y j‖ ≤ ∑ j, ‖w j x * y j‖ := norm_sum_le _ _
      _ ≤ ∑ j, w j x * ‖y‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hnW j x)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (hnW j x)
      _ = (∑ j, w j x) * ‖y‖ := (Finset.sum_mul ..).symm
      _ ≤ (1 / ell) * ‖y‖ := mul_le_mul_of_nonneg_right (hsW x) (norm_nonneg _)
  have hcD : Continuous d := by
    dsimp [d]
    fun_prop
  let G (x : E) (s : S) : ℝ := -F (x + Z s)
  let D (x : E) (s : S) : E →L[ℝ] ℝ := d (x + Z s)
  have hm (x : E) : Measurable (fun s => x + Z s) := measurable_const.add hZ
  have hmG (x : E) : AEStronglyMeasurable (G x) μ :=
    ((hcF.measurable.comp (hm x)).neg).aestronglyMeasurable
  have hmD (x : E) : AEStronglyMeasurable (D x) μ :=
    (hcD.measurable.comp (hm x)).aestronglyMeasurable
  have hiG (x : E) : Integrable (G x) μ :=
    (integrable_const (1 : ℝ)).mono' (hmG x) <| Filter.Eventually.of_forall fun s => by
      change ‖-F (x + Z s)‖ ≤ 1
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (hF _).1]
      exact (hF _).2
  have hiD (x : E) : Integrable (D x) μ :=
    (integrable_const (1 / ell)).mono' (hmD x) <|
      Filter.Eventually.of_forall fun s => hd_bound (x + Z s)
  have hGD (x : E) (s : S) : HasFDerivAt (fun y => G y s) (D x s) x := by
    simpa only [G, D, Function.comp_def, ContinuousLinearMap.comp_id] using
      (hd (x + Z s)).comp x ((hasFDerivAt_id x).add_const (Z s))
  have hV (x : E) : HasFDerivAt V (∫ s, D x s ∂μ) x := by
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (s := Set.univ) (bound := fun _ => 1 / ell) (F := G) (F' := D)
      (Filter.univ_mem) (Filter.Eventually.of_forall hmG) (hiG x) (hmD x)
      (Filter.Eventually.of_forall fun s y _ => hd_bound (y + Z s))
      (integrable_const _) (Filter.Eventually.of_forall fun s y _ => hGD y s)
    simpa only [G, integral_neg, V] using h
  have hdiff : Differentiable ℝ V := fun x => (hV x).differentiableAt
  refine ⟨hF, fun j => ⟨hcW j, hnW j⟩, hsW, hdiff.continuous, hdiff, ?_⟩
  intro x j
  rw [(hV x).fderiv]
  let e : E := Pi.single j (1 : ℝ)
  change (∫ s, D x s ∂μ) e = _
  calc
    (∫ s, D x s ∂μ) e = ∫ s, D x s e ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm (hiD x)).symm
    _ = ∫ s, w j (x + Z s) ∂μ := by
      congr 1
      funext s
      change d (x + Z s) e = _
      rw [hd_apply]
      rw [Finset.sum_eq_single j]
      · simp [e, Pi.single, Function.update_apply]
      · intro k _ hk
        simp [e, Pi.single, Function.update_apply, hk]
      · simp
  /- @proof-region region.target-node.session.2036ac9695358067 end -/

end Statlib.Imported

