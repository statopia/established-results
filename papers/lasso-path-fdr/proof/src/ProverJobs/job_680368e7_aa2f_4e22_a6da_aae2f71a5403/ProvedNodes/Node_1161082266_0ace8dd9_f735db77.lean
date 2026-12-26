import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1072607809_cd93a419_2f232d62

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
theorem gaussian_product_column_norm_tail_0ace8dd9 : ∀ (n : ℕ) (hn : 0 < n)
    (d : ℝ) (hd : 0 < d),
    (Measure.pi (fun _ : Fin n => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
        {x : LassoVec n | d < |Real.sqrt (∑ i : Fin n, (x i) ^ (2 : ℕ)) - 1|} ≤
      ENNReal.ofReal (60 / (d ^ (4 : ℕ) * (n : ℝ) ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.e3d4d5d8acee8030 begin -/
  intro n hn d hd
  classical
  let γ : Measure (LassoVec n) :=
    Measure.pi (fun _ : Fin n => gaussianReal 0 ((n : ℝ≥0)⁻¹))
  let Q : LassoVec n → ℝ := fun x => ∑ i : Fin n, (x i) ^ 2
  let F : LassoVec n → ℝ := fun x => (Q x - 1) ^ 4
  change γ {x | d < |Real.sqrt (Q x) - 1|} ≤ _
  have hFmeas : Measurable F := by
    unfold F Q
    fun_prop
  let v : ℝ≥0 := ((n : ℝ≥0)⁻¹)
  let a : ℝ := v
  let μ : Measure ℝ := gaussianReal 0 v
  let H : ℝ → ℝ := fun t => t ^ 2 - a
  let P (m : ℕ) : Measure (LassoVec m) := Measure.pi (fun _ : Fin m => μ)
  let S (m : ℕ) (x : LassoVec m) : ℝ := ∑ i : Fin m, H (x i)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < v := by dsimp [v]; positivity
  have ha : a = (n : ℝ)⁻¹ := by simp [a, v]
  have hH : (∫ t, H t ∂μ) = 0 ∧
      (∫ t, H t ^ 2 ∂μ) = 2 * a ^ 2 ∧ (∫ t, H t ^ 4 ∂μ) = 60 * a ^ 4 :=
    gaussian_centered_square_moments_cd93a419 v hv
  obtain ⟨hH1, hH2, hH4⟩ := hH
  have hHi' (k r : ℕ) : Integrable (fun t => t ^ r * H t ^ k) μ := by
    induction k generalizing r with
    | zero =>
      simpa using (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
        (μ₀ := 0) (v := v) r 1 (by simp)).integrable (by norm_num)
    | succ k ih =>
      convert (ih (r + 2)).sub ((ih r).const_mul a) using 1
      funext t
      simp only [H, pow_succ, Pi.sub_apply]
      ring
  have hHi (k : ℕ) : Integrable (fun t => H t ^ k) μ := by simpa using hHi' k 0
  let e (m : ℕ) : LassoVec (m + 1) ≃ᵐ ℝ × LassoVec m :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let T (m : ℕ) (z : ℝ × LassoVec m) : ℝ := H z.1 + S m z.2
  have he (m : ℕ) : MeasurePreserving (e m) (P (m + 1)) (μ.prod (P m)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (m + 1))
  have hST (m : ℕ) (x : LassoVec (m + 1)) : S (m + 1) x = T m (e m x) := by
    simp [S, T, e, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply] <;> rfl
  let B (m k j : ℕ) (z : ℝ × LassoVec m) : ℝ :=
    (k.choose j : ℝ) * (H z.1 ^ j * S m z.2 ^ (k - j))
  have hB (m k : ℕ) (z : ℝ × LassoVec m) :
      T m z ^ k = ∑ j ∈ Finset.range (k + 1), B m k j z := by
    simpa only [T, B, mul_comm (↑(k.choose _) : ℝ)] using add_pow (H z.1) (S m z.2) k
  have hBi (m : ℕ) (hm : ∀ k, Integrable (fun x => S m x ^ k) (P m)) (k j : ℕ) :
      Integrable (B m k j) (μ.prod (P m)) :=
    ((hHi j).mul_prod (hm (k - j))).const_mul (k.choose j : ℝ)
  have hSi (m : ℕ) (k : ℕ) : Integrable (fun x => S m x ^ k) (P m) := by
    induction m generalizing k with
    | zero => simpa [S] using (integrable_const (μ := P 0) ((0 : ℝ) ^ k))
    | succ m ih =>
      have hTi : Integrable (fun z => T m z ^ k) (μ.prod (P m)) := by
        simpa only [hB m k] using
          integrable_finset_sum (Finset.range (k + 1)) (fun j _ => hBi m ih k j)
      have hcomp := memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hTi).comp_measurePreserving (he m))
      simpa only [Function.comp_def, hST m] using hcomp
  let J (m k : ℕ) : ℝ := ∫ x, S m x ^ k ∂P m
  let I (k : ℕ) : ℝ := ∫ t, H t ^ k ∂μ
  have hJrec (m k : ℕ) : J (m + 1) k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (I j * J m (k - j)) := by
    calc
      J (m + 1) k = ∫ z, T m z ^ k ∂(μ.prod (P m)) := by
        simpa only [J, hST m] using
          (he m).integral_comp (e m).measurableEmbedding (fun z => T m z ^ k)
      _ = ∑ j ∈ Finset.range (k + 1), ∫ z, B m k j z ∂(μ.prod (P m)) := by
        simp only [hB m k]
        exact integral_finset_sum _ (fun j _ => hBi m (hSi m) k j)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [B, I, J, integral_const_mul]
        rw [integral_prod_mul (μ := μ) (ν := P m) (fun t => H t ^ j)
          (fun x => S m x ^ (k - j))]
  have hI0 : I 0 = 1 := by simp [I, integral_const, measureReal_univ_eq_one]
  have hI1 : I 1 = 0 := by simpa only [I, pow_one] using hH1
  have hI2 : I 2 = 2 * a ^ 2 := hH2
  have hI4 : I 4 = 60 * a ^ 4 := hH4
  have hJ0 (m : ℕ) : J m 0 = 1 := by simp [J, integral_const, measureReal_univ_eq_one]
  have hJm (m : ℕ) : J m 1 = 0 ∧ J m 2 = 2 * (m : ℝ) * a ^ 2 ∧
      J m 4 ≤ 60 * (m : ℝ) ^ 2 * a ^ 4 := by
    induction m with
    | zero => norm_num [J, S]
    | succ m ih =>
      obtain ⟨hm1, hm2, hm4⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [hJrec]
        norm_num [Finset.sum_range_succ, hI0, hI1, hm1]
      · rw [hJrec, Nat.cast_succ]
        norm_num [Finset.sum_range_succ, hI0, hI1, hI2, hJ0, hm2]
        <;> ring
      · have h42 : (4 : ℕ).choose 2 = 6 := by decide
        have h := hJrec m 4
        norm_num [Finset.sum_range_succ, hI0, hI1, hI2, hI4, hJ0, hm1, hm2, h42] at h
        rw [h, Nat.cast_succ]
        have hma : 0 ≤ (m : ℝ) * a ^ 4 := by positivity
        nlinarith only [hm4, hma]
  have hSm (m : ℕ) : (∫ x, S m x ∂P m) = 0 ∧
      (∫ x, S m x ^ 2 ∂P m) = 2 * (m : ℝ) * a ^ 2 ∧
      (∫ x, S m x ^ 4 ∂P m) ≤ 60 * (m : ℝ) ^ 2 * a ^ 4 := by
    simpa only [J, pow_one] using hJm m
  have hFS : F = fun x => S n x ^ 4 := by
    funext x
    have hna : (n : ℝ) * a = 1 := by rw [ha]; field_simp
    simp [F, Q, S, H, Finset.sum_sub_distrib, hna]
  have hFint : Integrable F γ := by
    rw [hFS]
    exact hSi n 4
  have hFmoment : (∫ x, F x ∂γ) ≤ 60 / (n : ℝ) ^ 2 := by
    rw [hFS]
    change (∫ x, S n x ^ 4 ∂P n) ≤ _
    refine (hSm n).2.2.trans_eq ?_
    rw [ha]
    field_simp
    <;> ring
  have hsub : {x : LassoVec n | d < |Real.sqrt (Q x) - 1|} ⊆
      {x | d ^ 4 < F x} := by
    intro x hx
    change d < |Real.sqrt (Q x) - 1| at hx
    change d ^ 4 < (Q x - 1) ^ 4
    have hQ : 0 ≤ Q x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    have hs := Real.sqrt_nonneg (Q x)
    have he : Q x - 1 = (Real.sqrt (Q x) - 1) * (Real.sqrt (Q x) + 1) := by
      nlinarith [Real.sq_sqrt hQ]
    have ha : |Real.sqrt (Q x) - 1| ≤ |Q x - 1| := by
      rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (Q x) + 1)]
      nlinarith [mul_nonneg (abs_nonneg (Real.sqrt (Q x) - 1)) hs]
    have hp := pow_lt_pow_left₀ (hx.trans_le ha) hd.le  (by decide : (4 : ℕ) ≠ 0)
    rcases le_total 0 (Q x - 1) with h | h
    · simpa only [abs_of_nonneg h] using hp
    · rw [abs_of_nonpos h] at hp
      convert hp using 1 <;> ring
  have hd4 : 0 < d ^ 4 := pow_pos hd _
  calc
    _ ≤ γ {x | d ^ 4 < F x} := measure_mono hsub
    _ ≤ ENNReal.ofReal (∫ x, F x ∂γ) / ENNReal.ofReal (d ^ 4) :=
      Statlib.StatFoundation.Concentration.MomentType.markov_nonneg_rv_meas_gt_le_expectation_div
        γ F (d ^ 4) hFmeas (Filter.Eventually.of_forall (fun x => by dsimp [F]; positivity))
        hFint hd4
    _ = ENNReal.ofReal ((∫ x, F x ∂γ) / d ^ 4) := (ENNReal.ofReal_div_of_pos hd4).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (d ^ 4), ← div_div]
      exact div_le_div_of_nonneg_right hFmoment hd4.le
  /- @proof-region region.target-node.session.e3d4d5d8acee8030 end -/

end

end Statlib.Imported

