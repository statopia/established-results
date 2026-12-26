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
theorem bounded_independent_supnorm_log_bound_96d3cc2c : ∀ {S : Type*} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (n d : ℕ) (X : Fin n → S → Fin d → ℝ) (a L : ℝ)
    (hd : 1 ≤ d)
    (hMeas : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun X Q)
    (hCenter : ∀ i : Fin n, (∫ s : S, X i s ∂Q) = 0)
    (ha : 0 ≤ a) (hL : 1 ≤ L) (hLog : Real.log (d : ℝ) ≤ L)
    (haL : a * L ≤ 2)
    (hBound : ∀ i : Fin n, ∀ᵐ s ∂Q, ‖X i s‖ ≤ a)
    (hSecond : ∀ j : Fin d, (∑ i : Fin n, (∫ s : S, (X i s j) ^ (2 : ℕ) ∂Q)) ≤ 1),
    (∫ s : S, ‖∑ i : Fin n, X i s‖ ∂Q) ≤ 6 * Real.sqrt L := by
  /- @proof-region region.target-node.session.7208c732b2ba5249 begin -/
  intro S _ Q _ n d X a L hd hMeas hIndep hCenter ha hL hLog haL hBound hSecond
  let t : ℝ := Real.sqrt L / 2
  have hL0 : 0 < L := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hsqrt : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsqrtL : Real.sqrt L ≤ L := by
    nlinarith [Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L - 1)]
  have hta : t * a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsqrtL ha
    dsimp [t]
    nlinarith
  have hXi (i : Fin n) : Integrable (X i) Q :=
    Integrable.of_bound (hMeas i).aestronglyMeasurable a (hBound i)
  have hcoord (i : Fin n) (j : Fin d) : Measurable (fun s => X i s j) :=
    (measurable_pi_apply j).comp (hMeas i)
  have hcBound (i : Fin n) (j : Fin d) : ∀ᵐ s ∂Q, |X i s j| ≤ a := by
    filter_upwards [hBound i] with s hs
    exact (norm_le_pi_norm (X i s) j).trans hs
  have hcInt (i : Fin n) (j : Fin d) : Integrable (fun s => X i s j) Q :=
    Integrable.of_bound (hcoord i j).aestronglyMeasurable a (hcBound i j)
  have hcZero (i : Fin n) (j : Fin d) : (∫ s, X i s j ∂Q) = 0 := by
    let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change (∫ s, p (X i s) ∂Q) = 0
    rw [p.integral_comp_comm (hXi i), hCenter i, map_zero]
  have hcSq (i : Fin n) (j : Fin d) : Integrable (fun s => (X i s j)^2) Q := by
    refine Integrable.of_bound ((hcoord i j).pow_const 2).aestronglyMeasurable (a^2) ?_
    filter_upwards [hcBound i j] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq).2 (hs.trans_eq (abs_of_nonneg ha).symm)
  have hExpInt (f : S → ℝ) (hf : Measurable f) (C : ℝ)
      (hC : ∀ᵐ s ∂Q, f s ≤ C) : Integrable (fun s => Real.exp (f s)) Q := by
    refine Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) ?_
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hs
  have hSingle (b : ℝ) (hb : |b| ≤ t) (i : Fin n) (j : Fin d) :
      (∫ s, Real.exp (b * X i s j) ∂Q) ≤
        Real.exp (b^2 * ∫ s, (X i s j)^2 ∂Q) := by
    have hsmall : ∀ᵐ s ∂Q, |b * X i s j| ≤ 1 := by
      filter_upwards [hcBound i j] with s hs
      rw [abs_mul]
      exact (mul_le_mul hb hs (abs_nonneg _) ht.le).trans hta
    have he := hExpInt (fun s => b * X i s j) (measurable_const.mul (hcoord i j)) 1
      (hsmall.mono fun s hs => (le_abs_self _).trans hs)
    have hlin := (hcInt i j).const_mul b
    have hquad := (hcSq i j).const_mul (b^2)
    calc
      (∫ s, Real.exp (b * X i s j) ∂Q) ≤
          ∫ s, (1 + b * X i s j + b^2 * (X i s j)^2) ∂Q := by
        refine integral_mono_ae he (((integrable_const (1 : ℝ)).add hlin).add hquad) ?_
        filter_upwards [hsmall] with s hs
        have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs)
        rw [mul_pow] at h
        change Real.exp (b * X i s j) ≤ 1 + b * X i s j + b^2 * (X i s j)^2
        linarith
      _ = 1 + b^2 * ∫ s, (X i s j)^2 ∂Q := by
        have hadd := integral_add ((integrable_const (μ := Q) (1 : ℝ)).add hlin) hquad
        have hadd' := integral_add (integrable_const (μ := Q) (1 : ℝ)) hlin
        change (∫ s : S, (1 + b * X i s j + b^2 * (X i s j)^2) ∂Q) = _ at ⊢
        change (∫ s : S, (1 + b * X i s j + b^2 * (X i s j)^2) ∂Q) =
          (∫ s : S, (1 + b * X i s j) ∂Q) + (∫ s, b^2 * (X i s j)^2 ∂Q) at hadd
        rw [hadd, hadd', integral_const, integral_const_mul, integral_const_mul, hcZero i j]
        simp
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (b^2 * ∫ s, (X i s j)^2 ∂Q)
  let V : S → Fin d → ℝ := fun s => ∑ i, X i s
  have hMg (b : ℝ) (hb : |b| ≤ t) (j : Fin d) :
      (∫ s, Real.exp (b * V s j) ∂Q) ≤ Real.exp (t^2) := by
    let f : Fin n → (Fin d → ℝ) → ℝ := fun _ x => Real.exp (b * x j)
    have hf (i : Fin n) : Measurable (f i) :=
      (measurable_const.mul (measurable_pi_apply j)).exp
    have hfac := hIndep.integral_prod_comp (f := f) (fun i => (hMeas i).aemeasurable)
      (fun i => (hf i).aestronglyMeasurable)
    calc
      (∫ s, Real.exp (b * V s j) ∂Q) = ∏ i, ∫ s, Real.exp (b * X i s j) ∂Q := by
        convert hfac using 1
        apply integral_congr_ae
        filter_upwards [] with s
        rw [Finset.prod_apply]
        simp only [V, Finset.sum_apply, Finset.mul_sum, Real.exp_sum, f, Function.comp_apply]
      _ ≤ ∏ i, Real.exp (b^2 * ∫ s, (X i s j)^2 ∂Q) := by
        refine Finset.prod_le_prod (fun i _ => integral_nonneg (fun s => (Real.exp_pos _).le)) ?_
        exact fun i _ => hSingle b hb i j
      _ = Real.exp (b^2 * ∑ i, ∫ s, (X i s j)^2 ∂Q) := by
        rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ b^2 * 1 := mul_le_mul_of_nonneg_left (hSecond j) (sq_nonneg _)
          _ ≤ t^2 := by rw [mul_one]; exact sq_le_sq.mpr (hb.trans_eq (abs_of_pos ht).symm)
  have hVm : Measurable V := Finset.measurable_sum Finset.univ (fun i _ => hMeas i)
  have hVnorm : Integrable (fun s => ‖V s‖) Q :=
    (integrable_finset_sum Finset.univ (fun i _ => hXi i)).norm
  have hVbound : ∀ᵐ s ∂Q, ‖V s‖ ≤ (n : ℝ) * a := by
    filter_upwards [ae_all_iff.mpr hBound] with s hs
    calc
      ‖V s‖ ≤ ∑ i, ‖X i s‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => hs i)
      _ = _ := by simp
  have hVexp : Integrable (fun s => Real.exp (t * ‖V s‖)) Q :=
    hExpInt _ (hVm.norm.const_mul t) (t * ((n : ℝ) * a))
      (hVbound.mono fun s hs => mul_le_mul_of_nonneg_left hs ht.le)
  have hSignInt (b : ℝ) (j : Fin d) : Integrable (fun s => Real.exp (b * V s j)) Q := by
    refine hExpInt _ (((measurable_pi_apply j).comp hVm).const_mul b) (|b| * ((n : ℝ) * a)) ?_
    filter_upwards [hVbound] with s hs
    calc
      b * V s j ≤ |b * V s j| := le_abs_self _
      _ = |b| * |V s j| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_le_pi_norm (V s) j).trans hs) (abs_nonneg _)
  let W : S → ℝ := fun s => ∑ j, (Real.exp (t * V s j) + Real.exp (-t * V s j))
  have hWint : Integrable W Q :=
    integrable_finset_sum Finset.univ (fun j _ => (hSignInt t j).add (hSignInt (-t) j))
  have hPoint (s : S) : Real.exp (t * ‖V s‖) ≤ W s := by
    have hpair (j : Fin d) : Real.exp (t * V s j) + Real.exp (-t * V s j) ≤ W s :=
      Finset.single_le_sum (f := fun k : Fin d => Real.exp (t * V s k) + Real.exp (-t * V s k))
        (fun k _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j)
    have hj (j : Fin d) : Real.exp (t * |V s j|) ≤ W s := by
      by_cases h : 0 ≤ V s j
      · rw [abs_of_nonneg h]
        linarith [hpair j, Real.exp_pos (-t * V s j)]
      · rw [abs_of_nonpos (le_of_not_ge h), mul_neg, ← neg_mul]
        linarith [hpair j, Real.exp_pos (t * V s j)]
    let j₀ : Fin d := ⟨0, by omega⟩
    have hp : 0 < W s := (Real.exp_pos _).trans_le (hj j₀)
    have heq := Real.exp_log hp
    have habs (j : Fin d) : |V s j| ≤ Real.log (W s) / t := by
      apply (le_div_iff₀ ht).2
      rw [mul_comm]
      apply Real.exp_le_exp.mp
      rw [heq]
      exact hj j
    have hn : ‖V s‖ ≤ Real.log (W s) / t :=
      (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (habs j₀))).mpr habs
    rw [← heq]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm t] using (le_div_iff₀ ht).mp hn
  have hWmean : (∫ s, W s ∂Q) ≤ (d : ℝ) * (2 * Real.exp (t^2)) := by
    calc
      (∫ s, W s ∂Q) = ∑ j : Fin d, ∫ s, (Real.exp (t * V s j) + Real.exp (-t * V s j)) ∂Q :=
        integral_finset_sum Finset.univ (fun j _ => (hSignInt t j).add (hSignInt (-t) j))
      _ ≤ ∑ _j : Fin d, 2 * Real.exp (t^2) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hadd : (∫ s, (Real.exp (t * V s j) + Real.exp (-t * V s j)) ∂Q) =
            (∫ s, Real.exp (t * V s j) ∂Q) + (∫ s, Real.exp (-t * V s j) ∂Q) :=
          integral_add (hSignInt t j) (hSignInt (-t) j)
        rw [hadd]
        have hp := hMg t (by rw [abs_of_pos ht]) j
        have hm := hMg (-t) (by rw [abs_neg, abs_of_pos ht]) j
        linarith
      _ = _ := by simp
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun s : S => Set.mem_univ (t * ‖V s‖)))
    (hVnorm.const_mul t) hVexp
  change Real.exp (∫ s, t * ‖V s‖ ∂Q) ≤ ∫ s, Real.exp (t * ‖V s‖) ∂Q at hJ
  rw [integral_const_mul] at hJ
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlinear : t * (∫ s, ‖V s‖ ∂Q) ≤ Real.log (d : ℝ) + Real.log 2 + t^2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, Real.exp_add, Real.exp_log hdpos, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      mul_assoc]
    exact hJ.trans ((integral_mono_ae hVexp hWint (Filter.Eventually.of_forall hPoint)).trans hWmean)
  change (∫ s, ‖V s‖ ∂Q) ≤ 6 * Real.sqrt L
  apply le_of_mul_le_mul_left _ ht
  refine hlinear.trans ?_
  dsimp [t]
  nlinarith
  /- @proof-region region.target-node.session.7208c732b2ba5249 end -/

end Statlib.Imported

