import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped BigOperators

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem bernstein_weighted_coordinate_deviation_e06cbc7a : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m) (a : Fin d) (t : DataSpace d)
    (ht : ∀ i : Fin d, 0 ≤ t i ∧ t i ≤ 1),
    let beta : ℕ → ℕ → ℝ → ℝ :=
      fun r j u =>
        if j ≤ r then (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) else 0
    let w : (Fin d → Fin (m + 1)) → ℝ :=
      fun r =>
        if (r a : ℕ) < m then
          beta (m - 1) (r a : ℕ) (t a) *
            ∏ i ∈ Finset.univ.erase a, beta m (r i : ℕ) (t i)
        else 0
    (∀ r : Fin d → Fin (m + 1), 0 ≤ w r) ∧
      (∑ r : Fin d → Fin (m + 1), w r) = 1 ∧
        ∀ i : Fin d,
          (∑ r : Fin d → Fin (m + 1),
              w r * |((r i : ℕ) : ℝ) / (m : ℝ) - t i|) ≤
            1 / Real.sqrt (m : ℝ) := by
  /- @proof-region region.target-node.session.f0ae93025e6b4466 begin -/
  classical
  intro d m hd hm a t ht
  dsimp only
  set beta : ℕ → ℕ → ℝ → ℝ := fun r j u =>
    if j ≤ r then (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) else 0
  set w : (Fin d → Fin (m + 1)) → ℝ := fun r =>
    if (r a : ℕ) < m then
      beta (m - 1) (r a : ℕ) (t a) *
        ∏ i ∈ Finset.univ.erase a, beta m (r i : ℕ) (t i)
    else 0
  have hbeta_nonneg : ∀ (r j : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ beta r j u := by
    intro r j u hu0 hu1
    dsimp only [beta]
    split_ifs with hj
    · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) ?_
      exact pow_nonneg (sub_nonneg.mpr hu1) _
    · exact le_rfl
  have hbeta_sum : ∀ (r : ℕ) (u : ℝ),
      ∑ j ∈ Finset.range (r + 1), beta r j u = 1 := by
    intro r u
    calc
      ∑ j ∈ Finset.range (r + 1), beta r j u
          = ∑ j ∈ Finset.range (r + 1),
              u ^ j * (1 - u) ^ (r - j) * (Nat.choose r j : ℝ) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            dsimp only [beta]
            rw [if_pos hjr]
            ring
      _ = (u + (1 - u)) ^ r := by
            rw [(Commute.all u (1 - u)).add_pow r]
      _ = 1 := by
            rw [show u + (1 - u) = 1 by ring, one_pow]
  have hbeta_moment_one : ∀ (n : ℕ) (u : ℝ), 1 ≤ n →
      ∑ j ∈ Finset.range (n + 1), (j : ℝ) * beta n j u = (n : ℝ) * u := by
    intro n u hn
    rw [Finset.sum_range_succ']
    have hf0 : ((0 : ℕ) : ℝ) * beta n 0 u = 0 := by simp
    rw [hf0, add_zero]
    have hterm : ∀ k ∈ Finset.range n,
        ((((k + 1 : ℕ) : ℝ) * beta n (k + 1) u) =
          (n : ℝ) * u * beta (n - 1) k u) := by
      intro k hk
      have hklt : k < n := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ n := Nat.succ_le_iff.mpr hklt
      have hk0 : k ≤ n - 1 := by omega
      have hneq : n - (k + 1) = (n - 1) - k := by omega
      have hchoose : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
        have hnat := Nat.succ_mul_choose_eq (n - 1) k
        have hsub : n - 1 + 1 = n := by omega
        have hnat' : n * Nat.choose (n - 1) k = Nat.choose n (k + 1) * (k + 1) := by
          rw [← hsub]
          exact hnat
        exact_mod_cast hnat'.symm
      dsimp only [beta]
      rw [if_pos hk1, if_pos hk0]
      rw [pow_succ u k, hneq]
      have hchoose' : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
          (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
        rw [mul_comm, hchoose]
      calc
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose n (k + 1) : ℝ) * (u ^ k * u) *
            (1 - u) ^ ((n - 1) - k))
            = (((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) *
                (u ^ k * u) * (1 - u) ^ ((n - 1) - k) := by ring
        _ = ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) *
                (u ^ k * u) * (1 - u) ^ ((n - 1) - k) := by rw [hchoose']
        _ = (n : ℝ) * u * ((Nat.choose (n - 1) k : ℝ) * u ^ k *
                (1 - u) ^ ((n - 1) - k)) := by ring
    calc
      ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) * beta n (k + 1) u)
          = ∑ k ∈ Finset.range n, (n : ℝ) * u * beta (n - 1) k u := by
            exact Finset.sum_congr rfl hterm
      _ = (n : ℝ) * u * ∑ k ∈ Finset.range n, beta (n - 1) k u := by
            rw [Finset.mul_sum]
      _ = (n : ℝ) * u := by
            have hsum := hbeta_sum (n - 1) u
            have hsub : n - 1 + 1 = n := by omega
            rw [hsub] at hsum
            rw [hsum]
            ring
  have hbeta_factorial_moment : ∀ (n : ℕ) (u : ℝ), 2 ≤ n →
      (∑ j ∈ Finset.range (n + 1),
          (j : ℝ) * (((j - 1 : ℕ) : ℝ)) * beta n j u) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 := by
    intro n u hn
    rw [Finset.sum_range_succ']
    have hzero : ((0 : ℕ) : ℝ) * ((((0 - 1 : ℕ)) : ℝ)) * beta n 0 u = 0 := by simp
    rw [hzero, add_zero]
    let f : ℕ → ℝ := fun k =>
      ((k + 1 : ℕ) : ℝ) * (k : ℝ) * beta n (k + 1) u
    have hsimp : (∑ k ∈ Finset.range n,
        (((k + 1 : ℕ) : ℝ) * ((((k + 1 - 1 : ℕ)) : ℝ)) * beta n (k + 1) u)) =
        ∑ k ∈ Finset.range n, f k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [f]
    rw [hsimp]
    have hrange : (∑ k ∈ Finset.range n, f k) =
        ∑ k ∈ Finset.range (n - 1 + 1), f k := by
      rw [show n - 1 + 1 = n by omega]
    rw [hrange]
    rw [Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, add_zero]
    have hterm : ∀ l ∈ Finset.range (n - 1),
        f (l + 1) =
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 * beta (n - 2) l u := by
      intro l hl
      have hllt : l < n - 1 := Finset.mem_range.mp hl
      have hle : l ≤ n - 2 := by omega
      have hle2 : l + 2 ≤ n := by omega
      have hneq : n - (l + 2) = n - 2 - l := by omega
      have h1raw := Nat.succ_mul_choose_eq (n - 1) (l + 1)
      have h1 : Nat.choose n (l + 2) * (l + 2) =
          n * Nat.choose (n - 1) (l + 1) := by
        have hsub : n - 1 + 1 = n := by omega
        rw [← hsub]
        simpa [Nat.add_assoc] using h1raw.symm
      have h2raw := Nat.succ_mul_choose_eq (n - 2) l
      have h2 : Nat.choose (n - 1) (l + 1) * (l + 1) =
          (n - 1) * Nat.choose (n - 2) l := by
        have hsub : n - 2 + 1 = n - 1 := by omega
        rw [← hsub]
        exact h2raw.symm
      have hid : Nat.choose n (l + 2) * (l + 2) * (l + 1) =
          n * (n - 1) * Nat.choose (n - 2) l := by
        calc
          Nat.choose n (l + 2) * (l + 2) * (l + 1)
              = (n * Nat.choose (n - 1) (l + 1)) * (l + 1) := by rw [h1]
          _ = n * (Nat.choose (n - 1) (l + 1) * (l + 1)) := by rw [Nat.mul_assoc]
          _ = n * ((n - 1) * Nat.choose (n - 2) l) := by rw [h2]
          _ = n * (n - 1) * Nat.choose (n - 2) l := by rw [Nat.mul_assoc]
      have hchooseR : ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) *
          (Nat.choose n (l + 2) : ℝ) =
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) l : ℝ) := by
        have hidR : (Nat.choose n (l + 2) : ℝ) * ((l + 2 : ℕ) : ℝ) *
            ((l + 1 : ℕ) : ℝ) =
            (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) l : ℝ) := by
          exact_mod_cast hid
        calc
          ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * (Nat.choose n (l + 2) : ℝ)
              = (Nat.choose n (l + 2) : ℝ) * ((l + 2 : ℕ) : ℝ) *
                  ((l + 1 : ℕ) : ℝ) := by ring
          _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) l : ℝ) := hidR
      dsimp only [f]
      dsimp only [beta]
      have hpow : u ^ (l + 2) = u ^ l * u ^ 2 := pow_add u l 2
      rw [if_pos hle2, if_pos hle, hneq, hpow]
      calc
        ((l + 1 + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ)) *
            ((Nat.choose n (l + 1 + 1) : ℝ) * (u ^ l * u ^ 2) *
              (1 - u) ^ (n - 2 - l))
            = (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) *
                (Nat.choose n (l + 2) : ℝ)) * (u ^ l * u ^ 2) *
                  (1 - u) ^ (n - 2 - l) := by ring
        _ = ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) l : ℝ)) *
                (u ^ l * u ^ 2) * (1 - u) ^ (n - 2 - l) := by rw [hchooseR]
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 *
              ((Nat.choose (n - 2) l : ℝ) * u ^ l *
                (1 - u) ^ (n - 2 - l)) := by ring
    calc
      ∑ l ∈ Finset.range (n - 1), f (l + 1)
          = ∑ l ∈ Finset.range (n - 1),
              (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 * beta (n - 2) l u := by
            exact Finset.sum_congr rfl hterm
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 *
            ∑ l ∈ Finset.range (n - 1), beta (n - 2) l u := by
            rw [Finset.mul_sum]
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 := by
            have hsum := hbeta_sum (n - 2) u
            have hsub : n - 2 + 1 = n - 1 := by omega
            rw [hsub] at hsum
            rw [hsum]
            ring
  have hbeta_moment_two : ∀ (n : ℕ) (u : ℝ), 1 ≤ n →
      (∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 * beta n j u) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 + (n : ℝ) * u := by
    intro n u hn
    by_cases hn2 : 2 ≤ n
    · have hpoint : ∀ j : ℕ,
          (j : ℝ) ^ 2 =
            (j : ℝ) * (((j - 1 : ℕ) : ℝ)) + (j : ℝ) := by
        intro j
        by_cases hj0 : j = 0
        · subst j
          norm_num
        · have hpos : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hcast : (((j - 1 : ℕ)) : ℝ) = (j : ℝ) - 1 := by
            have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sub_add_cancel hpos)
            push_cast at h
            linarith
          rw [hcast]
          ring
      calc
        ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 * beta n j u
            = ∑ j ∈ Finset.range (n + 1),
                (((j : ℝ) * (((j - 1 : ℕ) : ℝ)) + (j : ℝ)) * beta n j u) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [hpoint j]
        _ = ∑ j ∈ Finset.range (n + 1),
                ((j : ℝ) * (((j - 1 : ℕ) : ℝ)) * beta n j u +
                  (j : ℝ) * beta n j u) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ = (∑ j ∈ Finset.range (n + 1),
                (j : ℝ) * (((j - 1 : ℕ) : ℝ)) * beta n j u) +
              (∑ j ∈ Finset.range (n + 1), (j : ℝ) * beta n j u) := by
              rw [Finset.sum_add_distrib]
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ 2 + (n : ℝ) * u := by
              rw [hbeta_factorial_moment n u hn2, hbeta_moment_one n u hn]
    · have hn1 : n = 1 := by omega
      subst n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      dsimp only [beta]
      norm_num
  have hcauchy_finset : ∀ (s : Finset ℕ) (p z : ℕ → ℝ),
      (∀ j ∈ s, 0 ≤ p j) → (∑ j ∈ s, p j = 1) →
      (∑ j ∈ s, p j * |z j|) ≤ Real.sqrt (∑ j ∈ s, p j * (z j) ^ 2) := by
    intro s p z hp hs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j => Real.sqrt (p j)) (fun j => Real.sqrt (p j) * |z j|)
    have hleft : (∑ j ∈ s, Real.sqrt (p j) * (Real.sqrt (p j) * |z j|)) =
        ∑ j ∈ s, p j * |z j| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← mul_assoc, Real.mul_self_sqrt (hp j hj)]
    have hsumf : (∑ j ∈ s, (Real.sqrt (p j)) ^ 2) = ∑ j ∈ s, p j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Real.sq_sqrt (hp j hj)
    have hsumg : (∑ j ∈ s, (Real.sqrt (p j) * |z j|) ^ 2) =
        ∑ j ∈ s, p j * (z j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_pow, Real.sq_sqrt (hp j hj), sq_abs]
    have hsq : (∑ j ∈ s, p j * |z j|) ^ 2 ≤
        (∑ j ∈ s, p j) * (∑ j ∈ s, p j * (z j) ^ 2) := by
      rw [← hleft, ← hsumf, ← hsumg]
      exact hcs
    refine (Real.le_sqrt ?hx ?hy).mpr ?_
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (abs_nonneg _)
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (sq_nonneg _)
    · simpa [hs] using hsq
  have hmR : (m : ℝ) ≠ 0 := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact ne_of_gt hmpos
  have hbeta_second_moment : ∀ (n : ℕ) (u : ℝ), 1 ≤ n →
      (∑ j ∈ Finset.range (n + 1),
          beta n j u * (((j : ℝ) / (m : ℝ) - u) ^ 2)) =
        (((n : ℝ) * u * (1 - u)) + (((n : ℝ) - (m : ℝ)) ^ 2) * u ^ 2) /
          (m : ℝ) ^ 2 := by
    intro n u hn
    have hpoint : ∀ j : ℕ,
        beta n j u * (((j : ℝ) / (m : ℝ) - u) ^ 2) =
          (1 / (m : ℝ) ^ 2) * (((j : ℝ) ^ 2) * beta n j u) -
            (2 * u / (m : ℝ)) * ((j : ℝ) * beta n j u) +
              u ^ 2 * beta n j u := by
      intro j
      field_simp [hmR]
      ring
    calc
      ∑ j ∈ Finset.range (n + 1),
          beta n j u * (((j : ℝ) / (m : ℝ) - u) ^ 2)
          = ∑ j ∈ Finset.range (n + 1),
              ((1 / (m : ℝ) ^ 2) * (((j : ℝ) ^ 2) * beta n j u) -
                (2 * u / (m : ℝ)) * ((j : ℝ) * beta n j u) +
                  u ^ 2 * beta n j u) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hpoint j
      _ = (∑ j ∈ Finset.range (n + 1),
              (1 / (m : ℝ) ^ 2) * (((j : ℝ) ^ 2) * beta n j u)) -
            (∑ j ∈ Finset.range (n + 1),
              (2 * u / (m : ℝ)) * ((j : ℝ) * beta n j u)) +
            (∑ j ∈ Finset.range (n + 1), u ^ 2 * beta n j u) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (1 / (m : ℝ) ^ 2) *
              (∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 * beta n j u) -
            (2 * u / (m : ℝ)) *
              (∑ j ∈ Finset.range (n + 1), (j : ℝ) * beta n j u) +
            u ^ 2 * (∑ j ∈ Finset.range (n + 1), beta n j u) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (((n : ℝ) * u * (1 - u)) + (((n : ℝ) - (m : ℝ)) ^ 2) * u ^ 2) /
            (m : ℝ) ^ 2 := by
            rw [hbeta_moment_two n u hn, hbeta_moment_one n u hn, hbeta_sum n u]
            have hnsubR : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
              have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sub_add_cancel hn)
              push_cast at h
              linarith
            rw [hnsubR]
            field_simp [hmR]
            ring
  have hdev_range : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 0 ≤ u → u ≤ 1 →
      (((n : ℝ) * u * (1 - u) + (((n : ℝ) - (m : ℝ)) ^ 2) * u ^ 2) /
          (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) →
      (∑ j ∈ Finset.range (n + 1),
          beta n j u * |(j : ℝ) / (m : ℝ) - u|) ≤
        1 / Real.sqrt (m : ℝ) := by
    intro n u hn hu0 hu1 hsec
    have hp : ∀ j ∈ Finset.range (n + 1), 0 ≤ beta n j u := by
      intro j hj
      exact hbeta_nonneg n j u hu0 hu1
    have hcs := hcauchy_finset (Finset.range (n + 1))
      (fun j => beta n j u) (fun j => (j : ℝ) / (m : ℝ) - u)
      hp (hbeta_sum n u)
    have hsec_le : (∑ j ∈ Finset.range (n + 1),
        beta n j u * (((j : ℝ) / (m : ℝ) - u) ^ 2)) ≤ 1 / (m : ℝ) := by
      rw [hbeta_second_moment n u hn]
      exact hsec
    have hsqrt_eq : Real.sqrt (1 / (m : ℝ)) = 1 / Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_div (x := 1) (y := (m : ℝ)) (show (0 : ℝ) ≤ 1 by norm_num)]
      simp
    calc
      ∑ j ∈ Finset.range (n + 1),
          beta n j u * |(j : ℝ) / (m : ℝ) - u|
          ≤ Real.sqrt (∑ j ∈ Finset.range (n + 1),
              beta n j u * (((j : ℝ) / (m : ℝ) - u) ^ 2)) := hcs
      _ ≤ Real.sqrt (1 / (m : ℝ)) := Real.sqrt_le_sqrt hsec_le
      _ = 1 / Real.sqrt (m : ℝ) := hsqrt_eq
  let g : Fin d → Fin (m + 1) → ℝ := fun i k =>
    if i = a then beta (m - 1) (k : ℕ) (t a) else beta m (k : ℕ) (t i)
  have hg_sum : ∀ i : Fin d, ∑ k : Fin (m + 1), g i k = 1 := by
    intro i
    by_cases hia : i = a
    · subst i
      have hg_eq : (∑ k : Fin (m + 1), g a k) =
          ∑ k : Fin (m + 1), beta (m - 1) (k : ℕ) (t a) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [g]
      rw [hg_eq]
      rw [Fin.sum_univ_eq_sum_range (fun j => beta (m - 1) j (t a)) (m + 1)]
      rw [Finset.sum_range_succ]
      have hbm : beta (m - 1) m (t a) = 0 := by
        dsimp only [beta]
        rw [if_neg (by omega)]
      rw [hbm, add_zero]
      have hsm := hbeta_sum (m - 1) (t a)
      simpa [show m - 1 + 1 = m by omega] using hsm
    · have hg_eq : (∑ k : Fin (m + 1), g i k) =
          ∑ k : Fin (m + 1), beta m (k : ℕ) (t i) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [g, hia]
      rw [hg_eq]
      rw [Fin.sum_univ_eq_sum_range (fun j => beta m j (t i)) (m + 1)]
      exact hbeta_sum m (t i)
  have hw_prod : ∀ r : Fin d → Fin (m + 1), w r = ∏ i, g i (r i) := by
    intro r
    by_cases hr : (r a : ℕ) < m
    · change (if (r a : ℕ) < m then
          beta (m - 1) (r a : ℕ) (t a) *
            ∏ i ∈ Finset.univ.erase a, beta m (r i : ℕ) (t i)
          else 0) = ∏ i, g i (r i)
      rw [if_pos hr]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (r i)) (Finset.mem_univ a)]
      congr 1
      · simp [g]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ a := (Finset.mem_erase.mp hi).1
        simp [g, hne]
    · have hlt : (r a : ℕ) < m + 1 := (r a).isLt
      have hle1 : (r a : ℕ) ≤ m := Nat.lt_succ_iff.mp hlt
      have hle2 : m ≤ (r a : ℕ) := Nat.le_of_not_gt hr
      have hra : (r a : ℕ) = m := le_antisymm hle1 hle2
      have hga : g a (r a) = 0 := by
        dsimp only [g]
        rw [if_pos rfl]
        dsimp only [beta]
        rw [if_neg (by omega)]
      have hprod0 : ∏ i, g i (r i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hga
      change (if (r a : ℕ) < m then
        beta (m - 1) (r a : ℕ) (t a) *
          ∏ i ∈ Finset.univ.erase a, beta m (r i : ℕ) (t i) else 0) =
        ∏ i, g i (r i)
      rw [if_neg hr, hprod0]
  have hsum_w : (∑ r : Fin d → Fin (m + 1), w r) = 1 := by
    calc
      ∑ r : Fin d → Fin (m + 1), w r
          = ∑ r : Fin d → Fin (m + 1), ∏ i, g i (r i) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hw_prod r
      _ = ∏ i, ∑ k : Fin (m + 1), g i k := (Fintype.prod_sum g).symm
      _ = 1 := by simp [hg_sum]
  have hcoord_reduce : ∀ i : Fin d,
      (∑ r : Fin d → Fin (m + 1),
          w r * |((r i : ℕ) : ℝ) / (m : ℝ) - t i|) =
        ∑ k : Fin (m + 1),
          g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i| := by
    intro i
    let F : Fin d → Fin (m + 1) → ℝ := fun j k =>
      if j = i then g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i| else g j k
    have hterm : ∀ r : Fin d → Fin (m + 1),
        w r * |((r i : ℕ) : ℝ) / (m : ℝ) - t i| = ∏ j, F j (r j) := by
      intro r
      rw [hw_prod r]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (r j))
        (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => F j (r j))
        (Finset.mem_univ i)]
      have hrest : (∏ j ∈ Finset.univ.erase i, F j (r j)) =
          ∏ j ∈ Finset.univ.erase i, g j (r j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [F, hne]
      rw [hrest]
      simp [F]
      ring
    calc
      ∑ r : Fin d → Fin (m + 1),
          w r * |((r i : ℕ) : ℝ) / (m : ℝ) - t i|
          = ∑ r : Fin d → Fin (m + 1), ∏ j, F j (r j) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hterm r
      _ = ∏ j, ∑ k : Fin (m + 1), F j k := (Fintype.prod_sum F).symm
      _ = (∑ k : Fin (m + 1),
              g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i|) := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun j => ∑ k : Fin (m + 1), F j k) (Finset.mem_univ i)]
            have hiF : (∑ k : Fin (m + 1), F i k) =
                ∑ k : Fin (m + 1),
                  g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i| := by
              apply Finset.sum_congr rfl
              intro k hk
              simp [F]
            rw [hiF]
            have hrest : (∏ j ∈ Finset.univ.erase i,
                ∑ k : Fin (m + 1), F j k) = 1 := by
              apply Finset.prod_eq_one
              intro j hj
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              have hjF : (∑ k : Fin (m + 1), F j k) =
                  ∑ k : Fin (m + 1), g j k := by
                apply Finset.sum_congr rfl
                intro k hk
                simp [F, hne]
              rw [hjF, hg_sum j]
            rw [hrest, mul_one]
  constructor
  · intro r
    change 0 ≤ (if (r a : ℕ) < m then
      beta (m - 1) (r a : ℕ) (t a) *
        ∏ i ∈ Finset.univ.erase a, beta m (r i : ℕ) (t i)
      else 0)
    split_ifs with hr
    · refine mul_nonneg (hbeta_nonneg (m - 1) (r a : ℕ) (t a) (ht a).1 (ht a).2) ?_
      exact Finset.prod_nonneg fun i _ => hbeta_nonneg m (r i : ℕ) (t i) (ht i).1 (ht i).2
    · exact le_rfl
  · constructor
    · exact hsum_w
    · intro i
      rw [hcoord_reduce i]
      by_cases hia : i = a
      · subst i
        have hga_fin_range : (∑ k : Fin (m + 1),
            g a k * |((k : ℕ) : ℝ) / (m : ℝ) - t a|) =
            ∑ j ∈ Finset.range (m + 1),
              beta (m - 1) j (t a) * |(j : ℝ) / (m : ℝ) - t a| := by
          calc
            ∑ k : Fin (m + 1),
                g a k * |((k : ℕ) : ℝ) / (m : ℝ) - t a|
                = ∑ k : Fin (m + 1),
                    beta (m - 1) (k : ℕ) (t a) *
                      |((k : ℕ) : ℝ) / (m : ℝ) - t a| := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  simp [g]
            _ = ∑ j ∈ Finset.range (m + 1),
                    beta (m - 1) j (t a) * |(j : ℝ) / (m : ℝ) - t a| := by
                  exact Fin.sum_univ_eq_sum_range
                    (fun j => beta (m - 1) j (t a) *
                      |(j : ℝ) / (m : ℝ) - t a|) (m + 1)
        rw [hga_fin_range, Finset.sum_range_succ]
        have hbm : beta (m - 1) m (t a) = 0 := by
          dsimp only [beta]
          rw [if_neg (by omega)]
        rw [hbm, zero_mul, add_zero]
        have hrange_change : (∑ j ∈ Finset.range m,
            beta (m - 1) j (t a) * |(j : ℝ) / (m : ℝ) - t a|) =
            ∑ j ∈ Finset.range (m - 1 + 1),
              beta (m - 1) j (t a) * |(j : ℝ) / (m : ℝ) - t a| := by
          rw [show m - 1 + 1 = m by omega]
        rw [hrange_change]
        apply hdev_range (m - 1) (t a) (by omega) (ht a).1 (ht a).2
        have hu0 := (ht a).1
        have hu1 := (ht a).2
        have hmpos : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast (show 0 < m by omega)
        have hm1cast : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
          have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sub_add_cancel (by omega : 1 ≤ m))
          push_cast at h
          linarith
        have hprod_le : t a * (1 - t a) ≤ 1 := by
          nlinarith [sq_nonneg (t a), hu1]
        have hsq_le : (t a) ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1), hu1]
        have hpart : ((m : ℝ) - 1) * t a * (1 - t a) ≤ (m : ℝ) - 1 := by
          have hm1nonneg : 0 ≤ (m : ℝ) - 1 := by linarith
          have h := mul_le_mul_of_nonneg_left hprod_le hm1nonneg
          rw [mul_one] at h
          simpa [mul_assoc] using h
        rw [hm1cast]
        have hdiff_sq : (((m : ℝ) - 1) - (m : ℝ)) ^ 2 = 1 := by ring
        have hnum_le : ((m : ℝ) - 1) * t a * (1 - t a) +
            ((((m : ℝ) - 1) - (m : ℝ)) ^ 2) * (t a) ^ 2 ≤ (m : ℝ) := by
          rw [hdiff_sq, one_mul]
          linarith [hpart, hsq_le]
        calc
          ((((m : ℝ) - 1) * t a * (1 - t a) +
              ((((m : ℝ) - 1) - (m : ℝ)) ^ 2) * (t a) ^ 2) /
                (m : ℝ) ^ 2)
              ≤ (m : ℝ) / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hnum_le (sq_nonneg (m : ℝ))
          _ = 1 / (m : ℝ) := by field_simp [hmR]
      · have hgi_fin_range : (∑ k : Fin (m + 1),
            g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i|) =
            ∑ j ∈ Finset.range (m + 1),
              beta m j (t i) * |(j : ℝ) / (m : ℝ) - t i| := by
          calc
            ∑ k : Fin (m + 1),
                g i k * |((k : ℕ) : ℝ) / (m : ℝ) - t i|
                = ∑ k : Fin (m + 1),
                    beta m (k : ℕ) (t i) *
                      |((k : ℕ) : ℝ) / (m : ℝ) - t i| := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  simp [g, hia]
            _ = ∑ j ∈ Finset.range (m + 1),
                    beta m j (t i) * |(j : ℝ) / (m : ℝ) - t i| := by
                  exact Fin.sum_univ_eq_sum_range
                    (fun j => beta m j (t i) *
                      |(j : ℝ) / (m : ℝ) - t i|) (m + 1)
        rw [hgi_fin_range]
        apply hdev_range m (t i) (by omega) (ht i).1 (ht i).2
        have hu0 := (ht i).1
        have hu1 := (ht i).2
        have hmpos : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast (show 0 < m by omega)
        have hprod_le : t i * (1 - t i) ≤ 1 := by
          nlinarith [sq_nonneg (t i), hu1]
        have hdiff_sq : ((m : ℝ) - (m : ℝ)) ^ 2 = 0 := by ring
        have hnum_le : (m : ℝ) * t i * (1 - t i) +
            (((m : ℝ) - (m : ℝ)) ^ 2) * (t i) ^ 2 ≤ (m : ℝ) := by
          rw [hdiff_sq, zero_mul, add_zero]
          have h := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hmpos)
          rw [mul_one] at h
          simpa [mul_assoc] using h
        calc
          (((m : ℝ) * t i * (1 - t i) +
              (((m : ℝ) - (m : ℝ)) ^ 2) * (t i) ^ 2) / (m : ℝ) ^ 2)
              ≤ (m : ℝ) / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hnum_le (sq_nonneg (m : ℝ))
          _ = 1 / (m : ℝ) := by field_simp [hmR]
  /- @proof-region region.target-node.session.f0ae93025e6b4466 end -/

end Statlib.Imported

