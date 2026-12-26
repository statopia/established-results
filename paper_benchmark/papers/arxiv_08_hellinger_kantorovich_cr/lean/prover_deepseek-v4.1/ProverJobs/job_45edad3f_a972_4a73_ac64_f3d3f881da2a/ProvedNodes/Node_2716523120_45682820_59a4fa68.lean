import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_385497088_54a3b011_91ccfb18

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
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
theorem bernstein_value_error_estimate_45682820 : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (g : DataSpace d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (H : ℝ) (hH : 0 ≤ H)
    (hsecond : ∀ (x : DataSpace d),
      (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a b : Fin d,
        |pderiv (fun y : DataSpace d => pderiv g y a) x b| ≤ H)
    (t : DataSpace d)
    (ht : ∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1),
    let beta : ℕ → ℤ → ℝ → ℝ := fun r j u =>
      if 0 ≤ j ∧ j ≤ (r : ℤ) then
        (Nat.choose r j.toNat : ℝ) * u ^ j.toNat * (1 - u) ^ (r - j.toNat)
      else 0;
    |(∑ k : Fin d → Fin (m + 1),
        g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
          (∏ i : Fin d, beta m ((k i).val : ℤ) (t i))) - g t|
      ≤ H * (d : ℝ) ^ 2 / (8 * (m : ℝ)) := by
  /- @proof-region region.target-node.session.98cf57ddba5b95ec begin -/
  intro d m hd hm g hg H hH hsecond t ht
  dsimp only
  let beta : ℕ → ℤ → ℝ → ℝ := fun r j u =>
    if 0 ≤ j ∧ j ≤ (r : ℤ) then
      (Nat.choose r j.toNat : ℝ) * u ^ j.toNat * (1 - u) ^ (r - j.toNat)
    else 0
  let x : (Fin d → Fin (m + 1)) → DataSpace d :=
    fun k i => ((k i).val : ℝ) / (m : ℝ)
  let δ : (Fin d → Fin (m + 1)) → Fin d → ℝ :=
    fun k i => x k i - t i
  let w : (Fin d → Fin (m + 1)) → ℝ :=
    fun k => ∏ i : Fin d, beta m ((k i).val : ℤ) (t i)
  change |(∑ k : Fin d → Fin (m + 1), g (x k) * w k) - g t|
      ≤ H * (d : ℝ) ^ 2 / (8 * (m : ℝ))
  have hbeta_nonneg : ∀ (r : ℕ) (j : ℤ) (u : ℝ), 0 ≤ u → u ≤ 1 →
      0 ≤ beta r j u := by
    intro r j u hu0 hu1
    simp only [beta]
    split_ifs with h
    · exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _))
        (pow_nonneg (sub_nonneg.mpr hu1) _)
    · exact le_rfl
  have hw_nonneg : ∀ k : Fin d → Fin (m + 1), 0 ≤ w k := by
    intro k
    exact Finset.prod_nonneg (fun i _ =>
      hbeta_nonneg m ((k i).val : ℤ) (t i) (ht i).1 (ht i).2)
  have hbinom_sum : ∀ (r : ℕ) (u : ℝ),
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) = 1 := by
    intro r u
    have h := add_pow u (1 - u) r
    have hu : u + (1 - u) = 1 := by ring
    rw [hu, one_pow] at h
    calc
      ∑ j ∈ Finset.range (r + 1),
          (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)
          = ∑ j ∈ Finset.range (r + 1),
              u ^ j * (1 - u) ^ (r - j) * (Nat.choose r j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 1 := by rw [← h]
  have hcoord0 : ∀ (u : ℝ), 0 ≤ u → u ≤ 1 →
      ∑ j : Fin (m + 1), beta m (j.val : ℤ) u = 1 := by
    intro u hu0 hu1
    rw [Fin.sum_univ_eq_sum_range (fun j => beta m (j : ℤ) u) (m + 1)]
    have hcongr :
        ∑ j ∈ Finset.range (m + 1), beta m (j : ℤ) u =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hcond : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ) :=
        ⟨by exact_mod_cast Nat.zero_le j, by exact_mod_cast hjle⟩
      simp [beta, hcond]
    rw [hcongr]
    exact hbinom_sum m u
  have hsum_w : ∑ k : Fin d → Fin (m + 1), w k = 1 := by
    rw [show (∑ k : Fin d → Fin (m + 1), w k) =
        ∑ k : Fin d → Fin (m + 1),
          ∏ i : Fin d, beta m ((k i).val : ℤ) (t i) by rfl]
    rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin (m + 1)) =>
      beta m (j.val : ℤ) (t i))]
    apply Finset.prod_eq_one
    intro i hi
    exact hcoord0 (t i) (ht i).1 (ht i).2
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hraw1 : ∀ (u : ℝ),
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) * (j : ℝ) =
          (m : ℝ) * u := by
    intro u
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range m,
        (Nat.choose m (k + 1) : ℝ) * u ^ (k + 1) *
            (1 - u) ^ (m - (k + 1)) * ((k + 1 : ℕ) : ℝ)
        = (m : ℝ) * u *
            ((Nat.choose (m - 1) k : ℝ) * u ^ k *
              (1 - u) ^ ((m - 1) - k)) := by
      intro k hk
      have hchoose_nat := Nat.succ_mul_choose_eq (m - 1) k
      have hsucc : (m - 1).succ = m := by omega
      rw [hsucc] at hchoose_nat
      have hchoose : (Nat.choose m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by
        exact_mod_cast hchoose_nat.symm
      have hexp : m - (k + 1) = (m - 1) - k := by omega
      rw [hexp]
      calc
        (Nat.choose m (k + 1) : ℝ) * u ^ (k + 1) *
              (1 - u) ^ ((m - 1) - k) * ((k + 1 : ℕ) : ℝ)
            = ((Nat.choose m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (u ^ k * u) * (1 - u) ^ ((m - 1) - k) := by
              rw [pow_succ]
              ring
        _ = ((m : ℝ) * (Nat.choose (m - 1) k : ℝ)) *
                (u ^ k * u) * (1 - u) ^ ((m - 1) - k) := by
              rw [hchoose]
        _ = (m : ℝ) * u *
              ((Nat.choose (m - 1) k : ℝ) * u ^ k *
                (1 - u) ^ ((m - 1) - k)) := by ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    have hS : (∑ k ∈ Finset.range m,
        (Nat.choose (m - 1) k : ℝ) * u ^ k *
          (1 - u) ^ ((m - 1) - k)) = 1 := by
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1]
      exact hbinom_sum (m - 1) u
    rw [hS]
    ring
  have hcoord_mean : ∀ (u : ℝ), 0 ≤ u → u ≤ 1 →
      ∑ j : Fin (m + 1),
        beta m (j.val : ℤ) u * (((j.val : ℝ) / (m : ℝ)) - u) = 0 := by
    intro u hu0 hu1
    rw [Fin.sum_univ_eq_sum_range
      (fun j => beta m (j : ℤ) u * (((j : ℝ) / (m : ℝ)) - u)) (m + 1)]
    let B : ℕ → ℝ := fun j =>
      (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j)
    have hcongr :
        ∑ j ∈ Finset.range (m + 1),
            beta m (j : ℤ) u * (((j : ℝ) / (m : ℝ)) - u)
          = ∑ j ∈ Finset.range (m + 1),
              B j * (((j : ℝ) / (m : ℝ)) - u) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hcond : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ) :=
        ⟨by exact_mod_cast Nat.zero_le j, by exact_mod_cast hjle⟩
      simp [B, beta, hcond]
    rw [hcongr]
    calc
      ∑ j ∈ Finset.range (m + 1),
          B j * (((j : ℝ) / (m : ℝ)) - u)
          = (1 / (m : ℝ)) * (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ)) -
              u * ∑ j ∈ Finset.range (m + 1), B j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = 0 := by
            rw [show (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ)) =
                (m : ℝ) * u from hraw1 u]
            rw [show (∑ j ∈ Finset.range (m + 1), B j) = 1 from hbinom_sum m u]
            field_simp [hm_ne]
            ring
  have hmoment1 : ∀ i : Fin d,
      ∑ k : Fin d → Fin (m + 1), w k * δ k i = 0 := by
    intro i
    let f : (j : Fin d) → Fin (m + 1) → ℝ := fun j q =>
      if j = i then
        beta m (q.val : ℤ) (t j) * (((q.val : ℝ) / (m : ℝ)) - t i)
      else
        beta m (q.val : ℤ) (t j)
    have hprod : ∀ k : Fin d → Fin (m + 1),
        (∏ j : Fin d, f j (k j)) = w k * δ k i := by
      intro k
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin d => f j (k j)) (Finset.mem_univ i)]
      have hfi : f i (k i) = beta m ((k i).val : ℤ) (t i) * δ k i := by
        dsimp [f]
        rw [if_pos rfl]
      rw [hfi]
      have herase :
          (∏ x ∈ Finset.univ.erase i, f x (k x)) =
            ∏ x ∈ Finset.univ.erase i, beta m ((k x).val : ℤ) (t x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hxne : x ≠ i := (Finset.mem_erase.mp hx).1
        simp only [f, if_neg hxne]
      rw [herase]
      have hw_split : w k =
          beta m ((k i).val : ℤ) (t i) *
            ∏ x ∈ Finset.univ.erase i, beta m ((k x).val : ℤ) (t x) := by
        simp only [w]
        exact (Finset.mul_prod_erase Finset.univ
          (fun x : Fin d => beta m ((k x).val : ℤ) (t x))
          (Finset.mem_univ i)).symm
      rw [hw_split]
      ring
    calc
      ∑ k : Fin d → Fin (m + 1), w k * δ k i
          = ∑ k : Fin d → Fin (m + 1), ∏ j : Fin d, f j (k j) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (hprod k).symm
      _ = ∏ j : Fin d, ∑ q : Fin (m + 1), f j q := by
            rw [Fintype.prod_sum]
      _ = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp only [f, if_pos rfl]
            exact hcoord_mean (t i) (ht i).1 (ht i).2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
    simpa using h
  have hraw_fall2 : ∀ (u : ℝ),
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) *
          (j : ℝ) * ((j : ℝ) - 1) =
            (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 := by
    intro u
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hm1 : m = (m - 1) + 1 := by omega
    have hm_range : Finset.range m = Finset.range ((m - 1) + 1) :=
      congrArg Finset.range hm1
    rw [hm_range]
    rw [Finset.sum_range_succ']
    have h1zero :
        (Nat.choose m (0 + 1) : ℝ) * u ^ (0 + 1) *
          (1 - u) ^ (m - (0 + 1)) *
          ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) = 0 := by
      norm_num
    rw [h1zero, add_zero]
    have hterm2 : ∀ k ∈ Finset.range (m - 1),
        (Nat.choose m (k + 1 + 1) : ℝ) * u ^ (k + 1 + 1) *
            (1 - u) ^ (m - (k + 1 + 1)) *
            ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)
        = (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 *
            ((Nat.choose (m - 2) k : ℝ) * u ^ k *
              (1 - u) ^ ((m - 2) - k)) := by
      intro k hk
      have hklt : k < m - 1 := Finset.mem_range.mp hk
      have hA_nat := Nat.succ_mul_choose_eq (m - 1) (k + 1)
      have hsuccA : (m - 1).succ = m := by omega
      rw [hsuccA] at hA_nat
      have hA : (Nat.choose m (k + 1 + 1) : ℝ) *
            (((k + 1 + 1 : ℕ)) : ℝ) =
          (m : ℝ) * (Nat.choose (m - 1) (k + 1) : ℝ) := by
        exact_mod_cast hA_nat.symm
      have hB_nat := Nat.succ_mul_choose_eq (m - 2) k
      have hsuccB : (m - 2).succ = m - 1 := by omega
      rw [hsuccB] at hB_nat
      have hB : (Nat.choose (m - 1) (k + 1) : ℝ) *
            ((k + 1 : ℕ) : ℝ) =
          ((m - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) k : ℝ) := by
        exact_mod_cast hB_nat.symm
      have hB' : (Nat.choose (m - 1) (k + 1) : ℝ) *
            ((k + 1 : ℕ) : ℝ) =
          ((m : ℝ) - 1) * (Nat.choose (m - 2) k : ℝ) := by
        rw [← hm1cast]
        exact hB
      have hsub_one :
          (((k + 1 + 1 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hchoose2 :
          (Nat.choose m (k + 1 + 1) : ℝ) *
            (((k + 1 + 1 : ℕ) : ℝ) *
              (((k + 1 + 1 : ℕ) : ℝ) - 1)) =
            (m : ℝ) * ((m : ℝ) - 1) *
              (Nat.choose (m - 2) k : ℝ) := by
        rw [hsub_one]
        calc
          (Nat.choose m (k + 1 + 1) : ℝ) *
                (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
              = ((Nat.choose m (k + 1 + 1) : ℝ) *
                  ((k + 1 + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
          _ = ((m : ℝ) * (Nat.choose (m - 1) (k + 1) : ℝ)) *
                  ((k + 1 : ℕ) : ℝ) := by rw [hA]
          _ = (m : ℝ) * ((Nat.choose (m - 1) (k + 1) : ℝ) *
                  ((k + 1 : ℕ) : ℝ)) := by ring
          _ = (m : ℝ) * (((m : ℝ) - 1) *
                  (Nat.choose (m - 2) k : ℝ)) := by rw [hB']
          _ = (m : ℝ) * ((m : ℝ) - 1) *
                  (Nat.choose (m - 2) k : ℝ) := by ring
      have hpow : u ^ (k + 1 + 1) = u ^ k * u ^ 2 := by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]
      have hexp : m - (k + 1 + 1) = (m - 2) - k := by omega
      rw [hexp]
      calc
        (Nat.choose m (k + 1 + 1) : ℝ) * u ^ (k + 1 + 1) *
              (1 - u) ^ ((m - 2) - k) *
              ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)
            = ((Nat.choose m (k + 1 + 1) : ℝ) *
                (((k + 1 + 1 : ℕ) : ℝ) *
                  (((k + 1 + 1 : ℕ) : ℝ) - 1))) *
                (u ^ k * u ^ 2) * (1 - u) ^ ((m - 2) - k) := by
              rw [hpow]
              ring
        _ = ((m : ℝ) * ((m : ℝ) - 1) * (Nat.choose (m - 2) k : ℝ)) *
                (u ^ k * u ^ 2) * (1 - u) ^ ((m - 2) - k) := by
              rw [hchoose2]
        _ = (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 *
              ((Nat.choose (m - 2) k : ℝ) * u ^ k *
                (1 - u) ^ ((m - 2) - k)) := by ring
    rw [Finset.sum_congr rfl hterm2]
    rw [← Finset.mul_sum]
    have hS : (∑ k ∈ Finset.range (m - 1),
        (Nat.choose (m - 2) k : ℝ) * u ^ k *
          (1 - u) ^ ((m - 2) - k)) = 1 := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      rw [hm2]
      exact hbinom_sum (m - 2) u
    rw [hS]
    ring
  have hraw2 : ∀ (u : ℝ),
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) * (j : ℝ) ^ 2 =
          (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 + (m : ℝ) * u := by
    intro u
    calc
      ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) * (j : ℝ) ^ 2
          = (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) *
                (j : ℝ) * ((j : ℝ) - 1)) +
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j) *
                (j : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 + (m : ℝ) * u := by
            rw [hraw_fall2 u, hraw1 u]
  have hcoord_var : ∀ (u : ℝ), 0 ≤ u → u ≤ 1 →
      ∑ j : Fin (m + 1),
        beta m (j.val : ℤ) u * ((((j.val : ℝ) / (m : ℝ)) - u) ^ 2) ≤
          1 / (4 * (m : ℝ)) := by
    intro u hu0 hu1
    rw [Fin.sum_univ_eq_sum_range
      (fun j => beta m (j : ℤ) u * ((((j : ℝ) / (m : ℝ)) - u) ^ 2)) (m + 1)]
    let B : ℕ → ℝ := fun j =>
      (Nat.choose m j : ℝ) * u ^ j * (1 - u) ^ (m - j)
    have hcongr :
        ∑ j ∈ Finset.range (m + 1),
            beta m (j : ℤ) u * ((((j : ℝ) / (m : ℝ)) - u) ^ 2)
          = ∑ j ∈ Finset.range (m + 1),
              B j * ((((j : ℝ) / (m : ℝ)) - u) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hcond : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ) :=
        ⟨by exact_mod_cast Nat.zero_le j, by exact_mod_cast hjle⟩
      simp [B, beta, hcond]
    rw [hcongr]
    have hcalc :
        ∑ j ∈ Finset.range (m + 1),
            B j * ((((j : ℝ) / (m : ℝ)) - u) ^ 2) =
          u * (1 - u) / (m : ℝ) := by
      calc
        ∑ j ∈ Finset.range (m + 1),
            B j * ((((j : ℝ) / (m : ℝ)) - u) ^ 2)
            = (1 / (m : ℝ) ^ 2) *
                  (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ) ^ 2) -
                (2 * u / (m : ℝ)) *
                  (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ)) +
                u ^ 2 * ∑ j ∈ Finset.range (m + 1), B j := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ = u * (1 - u) / (m : ℝ) := by
              rw [show (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ) ^ 2) =
                  (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 + (m : ℝ) * u
                    from hraw2 u]
              rw [show (∑ j ∈ Finset.range (m + 1), B j * (j : ℝ)) =
                  (m : ℝ) * u from hraw1 u]
              rw [show (∑ j ∈ Finset.range (m + 1), B j) = 1
                    from hbinom_sum m u]
              field_simp [hm_ne]
              ring
    rw [hcalc]
    have huquad : u * (1 - u) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (u - (1 : ℝ) / 2)]
    calc
      u * (1 - u) / (m : ℝ) ≤ (1 / 4) / (m : ℝ) :=
        div_le_div_of_nonneg_right huquad (le_of_lt hm_pos)
      _ = 1 / (4 * (m : ℝ)) := by ring
  have hmoment2 : ∀ i : Fin d,
      ∑ k : Fin d → Fin (m + 1), w k * (δ k i) ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
    intro i
    let f : (j : Fin d) → Fin (m + 1) → ℝ := fun j q =>
      if j = i then
        beta m (q.val : ℤ) (t j) *
          ((((q.val : ℝ) / (m : ℝ)) - t i) ^ 2)
      else
        beta m (q.val : ℤ) (t j)
    have hprod : ∀ k : Fin d → Fin (m + 1),
        (∏ j : Fin d, f j (k j)) = w k * (δ k i) ^ 2 := by
      intro k
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin d => f j (k j)) (Finset.mem_univ i)]
      have hfi : f i (k i) =
          beta m ((k i).val : ℤ) (t i) * (δ k i) ^ 2 := by
        dsimp [f]
        rw [if_pos rfl]
      rw [hfi]
      have herase :
          (∏ x ∈ Finset.univ.erase i, f x (k x)) =
            ∏ x ∈ Finset.univ.erase i, beta m ((k x).val : ℤ) (t x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hxne : x ≠ i := (Finset.mem_erase.mp hx).1
        simp only [f, if_neg hxne]
      rw [herase]
      have hw_split : w k =
          beta m ((k i).val : ℤ) (t i) *
            ∏ x ∈ Finset.univ.erase i, beta m ((k x).val : ℤ) (t x) := by
        simp only [w]
        exact (Finset.mul_prod_erase Finset.univ
          (fun x : Fin d => beta m ((k x).val : ℤ) (t x))
          (Finset.mem_univ i)).symm
      rw [hw_split]
      ring
    calc
      ∑ k : Fin d → Fin (m + 1), w k * (δ k i) ^ 2
          = ∑ k : Fin d → Fin (m + 1), ∏ j : Fin d, f j (k j) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (hprod k).symm
      _ = ∏ j : Fin d, ∑ q : Fin (m + 1), f j q := by
            rw [Fintype.prod_sum]
      _ ≤ 1 / (4 * (m : ℝ)) := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun j : Fin d => ∑ q : Fin (m + 1), f j q)
              (Finset.mem_univ i)]
            have herase_sum :
                (∏ j ∈ Finset.univ.erase i,
                  ∑ q : Fin (m + 1), f j q) = 1 := by
              apply Finset.prod_eq_one
              intro j hj
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              simp only [f, if_neg hji]
              exact hcoord0 (t j) (ht j).1 (ht j).2
            rw [herase_sum, mul_one]
            simp only [f, if_pos rfl]
            exact hcoord_var (t i) (ht i).1 (ht i).2
  have hfderiv_basis : ∀ (f : DataSpace d → ℝ) (z w : DataSpace d),
      fderiv ℝ f z w = ∑ i : Fin d, w i * pderiv f z i := by
    intro f z w
    have hw : w = ∑ i : Fin d,
        w i • (Pi.single i (1 : ℝ) : DataSpace d) := by
      funext j
      simp [Pi.single_apply]
    calc
      fderiv ℝ f z w
          = fderiv ℝ f z (∑ i : Fin d,
              w i • (Pi.single i (1 : ℝ) : DataSpace d)) := by rw [← hw]
      _ = ∑ i : Fin d,
            fderiv ℝ f z (w i • (Pi.single i (1 : ℝ) : DataSpace d)) := by
            rw [map_sum]
      _ = ∑ i : Fin d, w i * pderiv f z i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [map_smul]
            simp [pderiv]
  have hpoint : ∀ k : Fin d → Fin (m + 1),
      |g (x k) - g t - ∑ i : Fin d, pderiv g t i * δ k i| ≤
        (H / 2) * (∑ i : Fin d, |δ k i|) ^ 2 := by
    intro k
    let v : DataSpace d := δ k
    let φ : ℝ → DataSpace d := fun s => t + s • v
    let h : ℝ → ℝ := fun s => g (φ s)
    have hx_cube : ∀ i : Fin d, x k i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hki : ((k i).val : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (k i).isLt
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
        (div_le_one hm_pos).mpr hki⟩
    have hφ_cube : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ i : Fin d, φ s i ∈ Set.Icc (0 : ℝ) 1 := by
      intro s hs i
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have ht0 : 0 ≤ t i := (ht i).1
      have ht1 : t i ≤ 1 := (ht i).2
      have hx0 : 0 ≤ x k i := (hx_cube i).1
      have hx1 : x k i ≤ 1 := (hx_cube i).2
      have hconv : φ s i = (1 - s) * t i + s * x k i := by
        simp [φ, v, δ, x]
        ring
      constructor
      · rw [hconv]
        exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr hs1) ht0) (mul_nonneg hs0 hx0)
      · rw [hconv]
        have hleft : (1 - s) * t i ≤ (1 - s) * 1 :=
          mul_le_mul_of_nonneg_left ht1 (sub_nonneg.mpr hs1)
        have hright : s * x k i ≤ s * 1 :=
          mul_le_mul_of_nonneg_left hx1 hs0
        nlinarith
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ v s := by
      intro s
      rw [hasDerivAt_pi]
      intro i
      have hcoord : HasDerivAt (fun y : ℝ => t i + y * v i) (v i) s := by
        have hbase := (hasDerivAt_id s).mul_const (v i)
        simpa using hbase.const_add (t i)
      simpa [φ] using hcoord
    have hfun_deriv : ∀ s : ℝ,
        HasDerivAt h (fderiv ℝ g (φ s) v) s := by
      intro s
      have hgdiff : DifferentiableAt ℝ g (φ s) :=
        hg.contDiffAt.differentiableAt (by simp)
      have hcomp := (hgdiff.hasFDerivAt).comp_hasDerivAt s (hφ_deriv s)
      simpa [h, Function.comp_def] using hcomp
    have hfderiv_contdiff :
        ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ g) :=
      hg.fderiv_right (m := (1 : WithTop ℕ∞)) (by
        have h21 : (1 : WithTop ℕ∞) + 1 = ((2 : ℕ∞) : WithTop ℕ∞) := by
          norm_num
        rw [h21]
        exact WithTop.coe_le_coe.mpr le_top)
    have hq_contdiff : ∀ i : Fin d,
        ContDiff ℝ (1 : WithTop ℕ∞)
          (fun z : DataSpace d => pderiv g z i) := by
      intro i
      have hconst : ContDiff ℝ (1 : WithTop ℕ∞)
          (fun _ : DataSpace d => (Pi.single i (1 : ℝ) : DataSpace d)) :=
        contDiff_const
      simpa [pderiv] using hfderiv_contdiff.clm_apply hconst
    have hq_diff : ∀ (i : Fin d) (z : DataSpace d),
        DifferentiableAt ℝ (fun y : DataSpace d => pderiv g y i) z := by
      intro i z
      exact (hq_contdiff i).contDiffAt.differentiableAt (by norm_num)
    have hpderiv1_deriv : ∀ (i : Fin d) (s : ℝ),
        HasDerivAt (fun r : ℝ => pderiv g (φ r) i)
          (fderiv ℝ (fun y : DataSpace d => pderiv g y i) (φ s) v) s := by
      intro i s
      have hcomp := (hq_diff i (φ s)).hasFDerivAt.comp_hasDerivAt s (hφ_deriv s)
      simpa [Function.comp_def] using hcomp
    let D : ℝ → ℝ := fun s =>
      ∑ i : Fin d, v i * ∑ j : Fin d, v j *
        pderiv (fun y : DataSpace d => pderiv g y i) (φ s) j
    have hfderiv_deriv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ => fderiv ℝ g (φ r) v) (D s) s := by
      intro s
      have hterms : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          HasDerivAt (fun r : ℝ => v i * pderiv g (φ r) i)
            (v i * fderiv ℝ (fun y : DataSpace d => pderiv g y i)
              (φ s) v) s := by
        intro i hi
        exact (hpderiv1_deriv i s).const_mul (v i)
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
        (A := fun (i : Fin d) (r : ℝ) => v i * pderiv g (φ r) i)
        (A' := fun (i : Fin d) => v i *
          fderiv ℝ (fun y : DataSpace d => pderiv g y i) (φ s) v)
        hterms
      have hE :
          (∑ i : Fin d, v i *
              fderiv ℝ (fun y : DataSpace d => pderiv g y i) (φ s) v) =
            D s := by
        simp only [D]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hfderiv_basis (fun y : DataSpace d => pderiv g y i) (φ s) v]
      rw [hE] at hsum
      have h_fe : (fun r : ℝ => fderiv ℝ g (φ r) v) =
          (fun r : ℝ => ∑ i : Fin d, v i * pderiv g (φ r) i) := by
        funext r
        exact hfderiv_basis g (φ r) v
      rw [h_fe]
      simpa using hsum
    have hD_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |D s| ≤ H * (∑ i : Fin d, |v i|) ^ 2 := by
      intro s hs
      have hD_rewrite :
          D s = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
            pderiv (fun y : DataSpace d => pderiv g y i) (φ s) j := by
        simp only [D]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hfactor :
          (∑ i : Fin d, ∑ j : Fin d, |v i| * |v j| * H) =
            H * (∑ i : Fin d, |v i|) * (∑ j : Fin d, |v j|) := by
        calc
          (∑ i : Fin d, ∑ j : Fin d, |v i| * |v j| * H)
              = ∑ i : Fin d,
                  |v i| * (H * ∑ j : Fin d, |v j|) := by
                apply Finset.sum_congr rfl
                intro i hi
                calc
                  ∑ j : Fin d, |v i| * |v j| * H
                      = ∑ j : Fin d, |v i| * (H * |v j|) := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        ring
                  _ = |v i| * ∑ j : Fin d, H * |v j| := by
                        exact (Finset.mul_sum Finset.univ
                          (fun j : Fin d => H * |v j|) (|v i|)).symm
                  _ = |v i| * (H * ∑ j : Fin d, |v j|) := by
                        rw [(Finset.mul_sum Finset.univ
                          (fun j : Fin d => |v j|) H).symm]
          _ = (∑ i : Fin d, |v i|) * (H * ∑ j : Fin d, |v j|) := by
                exact (Finset.sum_mul Finset.univ
                  (fun i : Fin d => |v i|)
                  (H * ∑ j : Fin d, |v j|)).symm
          _ = H * (∑ i : Fin d, |v i|) * (∑ j : Fin d, |v j|) := by
                ring
      calc
        |D s|
            = |∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
                pderiv (fun y : DataSpace d => pderiv g y i) (φ s) j| := by
              rw [hD_rewrite]
        _ ≤ ∑ i : Fin d,
              |∑ j : Fin d, (v i * v j) *
                pderiv (fun y : DataSpace d => pderiv g y i) (φ s) j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              |(v i * v j) *
                pderiv (fun y : DataSpace d => pderiv g y i) (φ s) j| := by
              apply Finset.sum_le_sum
              intro i hi
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i| * |v j| * H := by
              apply Finset.sum_le_sum
              intro i hi
              apply Finset.sum_le_sum
              intro j hj
              rw [abs_mul, abs_mul]
              have hc := hsecond (φ s) (hφ_cube s hs) i j
              exact mul_le_mul_of_nonneg_left hc
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = H * (∑ i : Fin d, |v i|) * (∑ j : Fin d, |v j|) := hfactor
        _ = H * (∑ i : Fin d, |v i|) ^ 2 := by ring
    have hφ_contdiff : ContDiff ℝ (2 : WithTop ℕ∞) φ := by
      have hlin : ContDiff ℝ (2 : WithTop ℕ∞) (fun s : ℝ => s • v) := by
        exact (contDiff_id : ContDiff ℝ (2 : WithTop ℕ∞) (fun s : ℝ => s)).smul
          (contDiff_const : ContDiff ℝ (2 : WithTop ℕ∞) (fun _ : ℝ => v))
      have hadd := (contDiff_const :
        ContDiff ℝ (2 : WithTop ℕ∞) (fun _ : ℝ => t)).add hlin
      simpa [φ] using hadd
    have hgle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have hh2 : ContDiff ℝ (2 : WithTop ℕ∞) h := by
      simpa [h, Function.comp_def] using (hg.of_le hgle).comp hφ_contdiff
    have hh_contDiffOn :
        ContDiffOn ℝ ((↑(1 : ℕ) : WithTop ℕ∞) + 1) h (Set.Icc (0 : ℝ) 1) := by
      simpa using hh2.contDiffOn
    have h_taylor := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := h) (x := 1) (x₀ := 0) (n := 1) (by norm_num) hh_contDiffOn
    obtain ⟨ξ, hξ_mem, hξ_raw⟩ := h_taylor
    have hξ_simpl :
        h 1 - taylorWithinEval h 1 (Set.Icc (0 : ℝ) 1) 0 1 =
          iteratedDeriv 2 h ξ / 2 := by
      simpa using hξ_raw
    have hUD : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
    have hh_at : ContDiffAt ℝ (1 : WithTop ℕ∞) h 0 :=
      hh2.contDiffAt.of_le (by norm_num)
    have htaylor_eval :
        taylorWithinEval h 1 (Set.Icc (0 : ℝ) 1) 0 1 =
          h 0 + deriv h 0 := by
      rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ]
      rw [taylor_within_zero_eval]
      simp only [Nat.cast_zero, zero_add, one_mul, Nat.factorial_zero,
        inv_one, pow_one, sub_zero, one_smul, add_zero]
      rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) hUD hh_at (by simp)]
      simp [iteratedDeriv_one]
    have hφ0 : φ 0 = t := by
      simp [φ]
    have hφ1 : φ 1 = x k := by
      funext i
      simp [φ, v, δ, x]
    have hh0 : h 0 = g t := by
      simp [h, hφ0]
    have hh1 : h 1 = g (x k) := by
      simp [h, hφ1]
    have hderiv0 :
        deriv h 0 = ∑ i : Fin d, pderiv g t i * δ k i := by
      rw [(hfun_deriv 0).deriv]
      rw [hφ0]
      rw [hfderiv_basis g t v]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [v]
      ring
    have hderiv_fun :
        deriv h = (fun s : ℝ => fderiv ℝ g (φ s) v) := by
      funext s
      exact (hfun_deriv s).deriv
    have hiter2_eq : iteratedDeriv 2 h ξ = D ξ := by
      have hstep1 : iteratedDeriv 2 h ξ = deriv (iteratedDeriv 1 h) ξ := by
        simpa using congrFun (iteratedDeriv_succ (n := 1) (f := h)) ξ
      rw [hstep1, iteratedDeriv_one, hderiv_fun]
      exact (hfderiv_deriv ξ).deriv
    have hmain_eq :
        g (x k) - g t - ∑ i : Fin d, pderiv g t i * δ k i =
          iteratedDeriv 2 h ξ / 2 := by
      rw [← hξ_simpl, htaylor_eval, hh1, hh0, hderiv0]
      ring
    have hξ_icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
    have hDξ := hD_bound ξ hξ_icc
    rw [hmain_eq, hiter2_eq, abs_div]
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    rw [habs2]
    nlinarith [hDξ]
  have hsum_second : ∀ i : Fin d,
      ∑ k : Fin d → Fin (m + 1), w k * δ k i ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
    intro i
    simpa [sq] using hmoment2 i
  have hcauchy_point : ∀ k : Fin d → Fin (m + 1),
      (∑ i : Fin d, |δ k i|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, δ k i ^ 2 := by
    intro k
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d => |δ k i|)
    simpa [Fintype.card_fin, sq_abs] using h
  have hweighted_second :
      ∑ k : Fin d → Fin (m + 1),
          w k * (∑ i : Fin d, |δ k i|) ^ 2 ≤
        (d : ℝ) ^ 2 / (4 * (m : ℝ)) := by
    have hstep :
        (∑ k : Fin d → Fin (m + 1),
            w k * ((d : ℝ) * ∑ i : Fin d, δ k i ^ 2)) =
          (d : ℝ) * ∑ i : Fin d,
            ∑ k : Fin d → Fin (m + 1), w k * δ k i ^ 2 := by
      calc
        (∑ k : Fin d → Fin (m + 1),
            w k * ((d : ℝ) * ∑ i : Fin d, δ k i ^ 2))
            = ∑ k : Fin d → Fin (m + 1),
                (d : ℝ) * ∑ i : Fin d, w k * δ k i ^ 2 := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [show w k * ((d : ℝ) * ∑ i : Fin d, δ k i ^ 2) =
                  (d : ℝ) * (w k * ∑ i : Fin d, δ k i ^ 2) by ring]
              rw [Finset.mul_sum]
        _ = (d : ℝ) * ∑ k : Fin d → Fin (m + 1),
              ∑ i : Fin d, w k * δ k i ^ 2 := by
              rw [← Finset.mul_sum]
        _ = (d : ℝ) * ∑ i : Fin d,
              ∑ k : Fin d → Fin (m + 1), w k * δ k i ^ 2 := by
              rw [Finset.sum_comm]
    calc
      ∑ k : Fin d → Fin (m + 1),
          w k * (∑ i : Fin d, |δ k i|) ^ 2
          ≤ ∑ k : Fin d → Fin (m + 1),
              w k * ((d : ℝ) * ∑ i : Fin d, δ k i ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hcauchy_point k) (hw_nonneg k)
      _ = (d : ℝ) * ∑ i : Fin d,
              ∑ k : Fin d → Fin (m + 1), w k * δ k i ^ 2 := hstep
      _ ≤ (d : ℝ) * ∑ i : Fin d, (1 / (4 * (m : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le d)
            apply Finset.sum_le_sum
            intro i hi
            exact hsum_second i
      _ = (d : ℝ) ^ 2 / (4 * (m : ℝ)) := by
            simp [Finset.sum_const, Fintype.card_fin]
            ring
  let L : (Fin d → Fin (m + 1)) → ℝ :=
    fun k => ∑ i : Fin d, pderiv g t i * δ k i
  let A : (Fin d → Fin (m + 1)) → ℝ :=
    fun k => g (x k) - g t - L k
  have hlin_zero : ∑ k : Fin d → Fin (m + 1), w k * L k = 0 := by
    calc
      ∑ k : Fin d → Fin (m + 1), w k * L k
          = ∑ k : Fin d → Fin (m + 1),
              ∑ i : Fin d, w k * (pderiv g t i * δ k i) := by
            apply Finset.sum_congr rfl
            intro k hk
            simp only [L]
            rw [Finset.mul_sum]
      _ = ∑ i : Fin d,
              ∑ k : Fin d → Fin (m + 1), w k * (pderiv g t i * δ k i) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin d, pderiv g t i *
              (∑ k : Fin d → Fin (m + 1), w k * δ k i) := by
            apply Finset.sum_congr rfl
            intro i hi
            calc
              ∑ k : Fin d → Fin (m + 1), w k * (pderiv g t i * δ k i)
                  = ∑ k : Fin d → Fin (m + 1),
                      pderiv g t i * (w k * δ k i) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
              _ = pderiv g t i *
                      (∑ k : Fin d → Fin (m + 1), w k * δ k i) := by
                    rw [Finset.mul_sum]
      _ = 0 := by
            simp [hmoment1]
  have hsum_delta :
      ∑ k : Fin d → Fin (m + 1), w k * (g (x k) - g t) =
        ∑ k : Fin d → Fin (m + 1), w k * A k := by
    have hsplit : ∀ k : Fin d → Fin (m + 1),
        w k * (g (x k) - g t) = w k * A k + w k * L k := by
      intro k
      simp only [A]
      ring
    rw [Finset.sum_congr rfl (fun k hk => hsplit k)]
    rw [Finset.sum_add_distrib, hlin_zero, add_zero]
  have hcollapse :
      (∑ k : Fin d → Fin (m + 1), g (x k) * w k) - g t =
        ∑ k : Fin d → Fin (m + 1), w k * (g (x k) - g t) := by
    calc
      (∑ k : Fin d → Fin (m + 1), g (x k) * w k) - g t
          = (∑ k : Fin d → Fin (m + 1), g (x k) * w k) -
              (∑ k : Fin d → Fin (m + 1), g t * w k) := by
            rw [← Finset.mul_sum, hsum_w, mul_one]
      _ = ∑ k : Fin d → Fin (m + 1),
              (g (x k) * w k - g t * w k) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ k : Fin d → Fin (m + 1), w k * (g (x k) - g t) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
  have hweighted_A :
      ∑ k : Fin d → Fin (m + 1), w k * |A k| ≤
        H * (d : ℝ) ^ 2 / (8 * (m : ℝ)) := by
    calc
      ∑ k : Fin d → Fin (m + 1), w k * |A k|
          ≤ ∑ k : Fin d → Fin (m + 1),
              w k * ((H / 2) * (∑ i : Fin d, |δ k i|) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hpoint k) (hw_nonneg k)
      _ = (H / 2) * ∑ k : Fin d → Fin (m + 1),
              w k * (∑ i : Fin d, |δ k i|) ^ 2 := by
            calc
              ∑ k : Fin d → Fin (m + 1),
                  w k * ((H / 2) * (∑ i : Fin d, |δ k i|) ^ 2)
                  = ∑ k : Fin d → Fin (m + 1),
                      (H / 2) * (w k * (∑ i : Fin d, |δ k i|) ^ 2) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
              _ = (H / 2) * ∑ k : Fin d → Fin (m + 1),
                      w k * (∑ i : Fin d, |δ k i|) ^ 2 := by
                    rw [← Finset.mul_sum]
      _ ≤ (H / 2) * ((d : ℝ) ^ 2 / (4 * (m : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hweighted_second
            exact div_nonneg hH (by norm_num : (0 : ℝ) ≤ 2)
      _ = H * (d : ℝ) ^ 2 / (8 * (m : ℝ)) := by
            ring
  calc
    |(∑ k : Fin d → Fin (m + 1), g (x k) * w k) - g t|
        = |∑ k : Fin d → Fin (m + 1), w k * A k| := by
          rw [hcollapse, hsum_delta]
    _ ≤ ∑ k : Fin d → Fin (m + 1), |w k * A k| :=
          Finset.abs_sum_le_sum_abs (fun k => w k * A k) Finset.univ
    _ = ∑ k : Fin d → Fin (m + 1), w k * |A k| := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
    _ ≤ H * (d : ℝ) ^ 2 / (8 * (m : ℝ)) := hweighted_A
  /- @proof-region region.target-node.session.98cf57ddba5b95ec end -/

end Statlib.Imported

