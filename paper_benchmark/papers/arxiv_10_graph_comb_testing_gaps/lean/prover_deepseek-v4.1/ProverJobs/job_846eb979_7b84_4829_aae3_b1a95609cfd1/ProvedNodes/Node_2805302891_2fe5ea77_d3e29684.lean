import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_d7613c4983579c33b2c2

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
theorem binomial_twod_moment_bound_2fe5ea77 : ∀ (m k d : ℕ) (hk_pos : 0 < k) (hk_le : k ≤ m) (hd : 1 ≤ d),
    let p : ℝ := (k : ℝ) / (m : ℝ)
    let lam : ℝ := (k : ℝ) ^ 2 / (m : ℝ)
    (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ) ^ (2 * d))
      ≤ ((2 * (d : ℝ)) / Real.log (1 + 2 * (d : ℝ) / lam)) ^ (2 * d) := by
  /- @proof-region region.target-node.session.de47c2b85cb6371d begin -/
  intro m k d hk_pos hk_le hd
  dsimp only
  set p : ℝ := (k : ℝ) / (m : ℝ) with hp_def
  set lam : ℝ := (k : ℝ) ^ 2 / (m : ℝ) with hlam_def
  have hm_pos : 0 < m := lt_of_lt_of_le hk_pos hk_le
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hkR_le_mR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
  have hp_pos : 0 < p := by
    rw [hp_def]
    exact div_pos hkR_pos hmR_pos
  have hp_le_one : p ≤ 1 := by
    rw [hp_def]
    exact (div_le_one hmR_pos).2 hkR_le_mR
  have hlam_pos : 0 < lam := by
    rw [hlam_def]
    exact div_pos (pow_pos hkR_pos 2) hmR_pos
  let pNN : NNReal := ⟨p, le_of_lt hp_pos⟩
  have hpNN_le : pNN ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simpa [pNN] using hp_le_one
  let q : PMF (Fin (k + 1)) := PMF.binomial pNN hpNN_le k
  let P : Measure (Fin (k + 1)) := q.toMeasure
  haveI hPprob : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure q
  let X : Fin (k + 1) → ℝ := fun i => (((i : ℕ) : ℕ) : ℝ)
  have hpNN_le_enn : (pNN : ENNReal) ≤ 1 := by
    exact_mod_cast hpNN_le
  have h_one_sub : ((1 : ENNReal) - (pNN : ENNReal)).toReal = 1 - p := by
    rw [ENNReal.toReal_sub_of_le hpNN_le_enn (by simp)]
    simp [pNN]
  have h_q_real (i : Fin (k + 1)) :
      (q i).toReal =
        (Nat.choose k (i : ℕ) : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (k - (i : ℕ)) := by
    simp [q, pNN, PMF.binomial_apply, h_one_sub, mul_assoc, mul_left_comm, mul_comm]
  have h_integral_eq_sum (f : Fin (k + 1) → ℝ) :
      ∫ i, f i ∂P = ∑ i : Fin (k + 1), (q i).toReal * f i := by
    rw [MeasureTheory.integral_fintype _ (Integrable.of_finite)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [P, MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton]
  have h_sum_id :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ))
        = (k : ℝ) * p := by
    let n : ℕ := k - 1
    have hk_eq : k = n + 1 := by
      dsimp [n]
      exact (Nat.sub_add_cancel hk_pos).symm
    let f : ℕ → ℝ := fun j =>
      (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ)
    change (∑ j ∈ Finset.range (k + 1), f j) = (k : ℝ) * p
    rw [Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, add_zero]
    have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
        f (j + 1) =
          ((k : ℝ) * p) *
            ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
      have hchoose : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)
          = ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
      dsimp [f]
      rw [hk_eq]
      calc
        (Nat.choose (n + 1) (j + 1) : ℝ) * p ^ (j + 1) *
              (1 - p) ^ (n + 1 - (j + 1)) * ((j + 1 : ℕ) : ℝ)
            = ((Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                p ^ (j + 1) * (1 - p) ^ (n - j) := by
              have hsub : n + 1 - (j + 1) = n - j := by omega
              rw [hsub]
              ring
        _ = (((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ)) *
              p ^ (j + 1) * (1 - p) ^ (n - j) := by rw [hchoose]
        _ = (((n + 1 : ℕ) : ℝ) * p) *
              ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
              rw [pow_succ]
              ring
    rw [Finset.sum_congr rfl hterm]
    rw [hk_eq]
    rw [← Finset.mul_sum]
    have hbin :
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)) = 1 := by
      have hsum_comm :
          (∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)) =
          ∑ j ∈ Finset.range (n + 1),
            p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hsum_comm, ← add_pow p (1 - p) n]
      have hp_add : p + (1 - p) = 1 := by ring
      rw [hp_add, one_pow]
    rw [hbin, mul_one]
  have h_int_X : ∫ i, X i ∂P = (k : ℝ) * p := by
    rw [h_integral_eq_sum X]
    calc
      (∑ i : Fin (k + 1), (q i).toReal * X i)
          = ∑ i : Fin (k + 1),
              (Nat.choose k (i : ℕ) : ℝ) * p ^ (i : ℕ) *
                (1 - p) ^ (k - (i : ℕ)) * ((i : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [h_q_real]
      _ = ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ) := by
            exact Fin.sum_univ_eq_sum_range
              (fun j : ℕ => (Nat.choose k j : ℝ) * p ^ j *
                (1 - p) ^ (k - j) * (j : ℝ)) (k + 1)
      _ = (k : ℝ) * p := h_sum_id
  have hlam_eq : lam = (k : ℝ) * p := by
    rw [hlam_def, hp_def]
    ring
  have hX_nonneg : ∀ᵐ i ∂P, 0 ≤ X i := by
    exact Filter.Eventually.of_forall (fun i => by simp [X])
  have hX_int : Integrable X P := Integrable.of_finite
  have hmu_pos : 0 < ∫ i, X i ∂P := by
    rw [h_int_X]
    positivity
  have h_mgf : ∀ t : ℝ, 0 < t →
      ∫ i, Real.exp (t * X i) ∂P ≤
        Real.exp ((∫ i, X i ∂P) * (Real.exp t - 1)) := by
    intro t ht
    rw [h_int_X]
    have h_exp_sum :
        ∫ i, Real.exp (t * X i) ∂P =
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
              Real.exp (t * (j : ℝ)) := by
      rw [h_integral_eq_sum (fun i => Real.exp (t * X i))]
      calc
        (∑ i : Fin (k + 1), (q i).toReal * Real.exp (t * X i))
            = ∑ i : Fin (k + 1),
                (Nat.choose k (i : ℕ) : ℝ) * p ^ (i : ℕ) *
                  (1 - p) ^ (k - (i : ℕ)) * Real.exp (t * ((i : ℕ) : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [h_q_real]
        _ = ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
                Real.exp (t * (j : ℝ)) := by
              exact Fin.sum_univ_eq_sum_range
                (fun j : ℕ => (Nat.choose k j : ℝ) * p ^ j *
                  (1 - p) ^ (k - j) * Real.exp (t * (j : ℝ))) (k + 1)
    have h_exp_binom :
        (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
              Real.exp (t * (j : ℝ))) =
          (1 + p * (Real.exp t - 1)) ^ k := by
      have hterm (j : ℕ) :
          (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
              Real.exp (t * (j : ℝ)) =
            (p * Real.exp t) ^ j * (1 - p) ^ (k - j) *
              (Nat.choose k j : ℝ) := by
        have h_exp_pow : (Real.exp t) ^ j = Real.exp (t * (j : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [← h_exp_pow, mul_pow]
        ring
      calc
        (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) *
              Real.exp (t * (j : ℝ)))
            = ∑ j ∈ Finset.range (k + 1),
                (p * Real.exp t) ^ j * (1 - p) ^ (k - j) *
                  (Nat.choose k j : ℝ) := by
              exact Finset.sum_congr rfl (fun j hj => hterm j)
        _ = (p * Real.exp t + (1 - p)) ^ k := by
              exact (add_pow (p * Real.exp t) (1 - p) k).symm
        _ = (1 + p * (Real.exp t - 1)) ^ k := by
              congr 1
              ring
    rw [h_exp_sum, h_exp_binom]
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hx_nonneg : 0 ≤ p * (Real.exp t - 1) :=
      mul_nonneg (le_of_lt hp_pos) (by linarith)
    have hbase_nonneg : 0 ≤ 1 + p * (Real.exp t - 1) := by linarith
    calc
      (1 + p * (Real.exp t - 1)) ^ k
          ≤ (Real.exp (p * (Real.exp t - 1))) ^ k := by
            apply pow_le_pow_left₀ hbase_nonneg
            simpa [add_comm] using Real.add_one_le_exp (p * (Real.exp t - 1))
      _ = Real.exp ((k : ℝ) * (p * (Real.exp t - 1))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (((k : ℝ) * p) * (Real.exp t - 1)) := by
            congr 1
            ring
  let μ : ℝ := ∫ i, X i ∂P
  have hμ_eq : μ = lam := by
    dsimp [μ]
    rw [h_int_X, ← hlam_eq]
  have hμ_pos : 0 < μ := by
    rw [hμ_eq]
    exact hlam_pos
  let r : ℝ := 2 * (d : ℝ)
  have hdR_pos : 0 < (d : ℝ) := by
    have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
    exact_mod_cast hd_pos
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_nat : r = ((2 * d : ℕ) : ℝ) := by
    dsimp [r]
    push_cast
    ring
  have h_ext := ext_moment_bound_of_ahle_2022_d7613c49
    P X hX_nonneg hX_int hmu_pos h_mgf r hr_pos
  have hpoint_ratio (i : Fin (k + 1)) :
      (X i / μ) ^ r = (μ ^ r)⁻¹ * (X i ^ r) := by
    rw [Real.div_rpow (by simp [X]) (le_of_lt hμ_pos) r]
    ring
  have h_ratio_int :
      ∫ i, (X i / μ) ^ r ∂P = (μ ^ r)⁻¹ * ∫ i, X i ^ r ∂P := by
    calc
      ∫ i, (X i / μ) ^ r ∂P
          = ∫ i, (μ ^ r)⁻¹ * (X i ^ r) ∂P := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall hpoint_ratio
      _ = (μ ^ r)⁻¹ * ∫ i, X i ^ r ∂P :=
            MeasureTheory.integral_const_mul (μ ^ r)⁻¹ (fun i => X i ^ r)
  have h_bound_rpow :
      ∫ i, X i ^ r ∂P ≤
        (r / Real.log (1 + r / μ)) ^ r := by
    have hμpow_pos : 0 < μ ^ r := Real.rpow_pos_of_pos hμ_pos r
    have hratio_bound :
        (μ ^ r)⁻¹ * ∫ i, X i ^ r ∂P ≤
          ((r / μ) / Real.log (1 + r / μ)) ^ r := by
      rw [← h_ratio_int]
      simpa [μ] using h_ext.1
    have h1 :
        μ ^ r * ((μ ^ r)⁻¹ * ∫ i, X i ^ r ∂P) ≤
          μ ^ r * (((r / μ) / Real.log (1 + r / μ)) ^ r) :=
      mul_le_mul_of_nonneg_left hratio_bound (le_of_lt hμpow_pos)
    have hcancel :
        μ ^ r * ((μ ^ r)⁻¹ * ∫ i, X i ^ r ∂P) =
          ∫ i, X i ^ r ∂P := by
      field_simp [hμpow_pos.ne']
    rw [hcancel] at h1
    have hL_pos : 0 < Real.log (1 + r / μ) := by
      apply Real.log_pos
      have hrμ_pos : 0 < r / μ := div_pos hr_pos hμ_pos
      linarith
    have hB_simpl :
        μ ^ r * (((r / μ) / Real.log (1 + r / μ)) ^ r) =
          (r / Real.log (1 + r / μ)) ^ r := by
      have hnum_nonneg : 0 ≤ r / μ := le_of_lt (div_pos hr_pos hμ_pos)
      have hL_nonneg : 0 ≤ Real.log (1 + r / μ) := le_of_lt hL_pos
      have hμpow_ne : μ ^ r ≠ 0 := (Real.rpow_pos_of_pos hμ_pos r).ne'
      have hLpow_ne : (Real.log (1 + r / μ)) ^ r ≠ 0 :=
        (Real.rpow_pos_of_pos hL_pos r).ne'
      calc
        μ ^ r * (((r / μ) / Real.log (1 + r / μ)) ^ r)
            = μ ^ r * ((r ^ r / μ ^ r) /
                (Real.log (1 + r / μ)) ^ r) := by
              rw [Real.div_rpow hnum_nonneg hL_nonneg r]
              rw [Real.div_rpow (le_of_lt hr_pos) (le_of_lt hμ_pos) r]
        _ = r ^ r / (Real.log (1 + r / μ)) ^ r := by
              field_simp [hμpow_ne, hLpow_ne]
        _ = (r / Real.log (1 + r / μ)) ^ r := by
              exact (Real.div_rpow (le_of_lt hr_pos) hL_nonneg r).symm
    rw [hB_simpl] at h1
    exact h1
  have h_rpow_nat_point (i : Fin (k + 1)) :
      X i ^ r = X i ^ (2 * d) := by
    rw [hr_nat, Real.rpow_natCast]
  have h_int_rpow_nat :
      ∫ i, X i ^ r ∂P = ∫ i, (X i) ^ (2 * d) ∂P := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall h_rpow_nat_point
  have h_moment_sum :
      ∫ i, (X i) ^ (2 * d) ∂P =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ) ^ (2 * d) := by
    rw [h_integral_eq_sum (fun i => (X i) ^ (2 * d))]
    calc
      (∑ i : Fin (k + 1), (q i).toReal * (X i) ^ (2 * d))
          = ∑ i : Fin (k + 1),
              (Nat.choose k (i : ℕ) : ℝ) * p ^ (i : ℕ) *
                (1 - p) ^ (k - (i : ℕ)) * ((i : ℕ) : ℝ) ^ (2 * d) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [h_q_real]
      _ = ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (j : ℝ) ^ (2 * d) := by
            exact Fin.sum_univ_eq_sum_range
              (fun j : ℕ => (Nat.choose k j : ℝ) * p ^ j *
                (1 - p) ^ (k - j) * (j : ℝ) ^ (2 * d)) (k + 1)
  have h_bound_nat :
      ∫ i, (X i) ^ (2 * d) ∂P ≤
        (r / Real.log (1 + r / μ)) ^ (2 * d) := by
    calc
      ∫ i, (X i) ^ (2 * d) ∂P = ∫ i, X i ^ r ∂P := h_int_rpow_nat.symm
      _ ≤ (r / Real.log (1 + r / μ)) ^ r := h_bound_rpow
      _ = (r / Real.log (1 + r / μ)) ^ (2 * d) := by
            rw [hr_nat, Real.rpow_natCast]
  have h_bound_lam :
      ∫ i, (X i) ^ (2 * d) ∂P ≤
        (r / Real.log (1 + r / lam)) ^ (2 * d) := by
    have h := h_bound_nat
    rwa [hμ_eq] at h
  rw [h_moment_sum] at h_bound_lam
  simpa [r] using h_bound_lam
  /- @proof-region region.target-node.session.de47c2b85cb6371d end -/

end Statlib.Imported

