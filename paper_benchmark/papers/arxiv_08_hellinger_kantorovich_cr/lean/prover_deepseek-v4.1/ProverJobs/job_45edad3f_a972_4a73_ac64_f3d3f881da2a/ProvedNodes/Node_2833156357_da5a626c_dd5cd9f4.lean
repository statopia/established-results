import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem uniform_bernstein_value_error_universe_poly_da5a626c : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (g : X × ℝ → ℝ)
    (hg : ContinuousOn g (Set.prod (Set.univ : Set X) (Set.Icc (0 : ℝ) 1)))
    (eps : ℝ) (heps : 0 < eps),
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ m : ℕ, M ≤ m → ∀ x : X, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        |(∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
          - g (x, t)| ≤ eps := by
  /- @proof-region region.target-node.session.a67e63126e8f5255 begin -/
  intro X _ _ _ g hg eps heps
  let S : Set (X × ℝ) := Set.prod (Set.univ : Set X) (Set.Icc (0 : ℝ) 1)
  have hgS : ContinuousOn g S := by simpa [S] using hg
  have hScompact : IsCompact S := by
    dsimp [S]
    exact isCompact_univ.prod CompactIccSpace.isCompact_Icc
  have huc : UniformContinuousOn g S := hScompact.uniformContinuousOn_of_continuous hgS
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (eps / 2) (by linarith)
  obtain ⟨C, hC⟩ := hScompact.exists_bound_of_continuousOn hgS
  let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0
  have hBbound : ∀ x : X, ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → |g (x, u)| ≤ B := by
    intro x u hu
    have hmem : (x, u) ∈ S := by
      exact ⟨trivial, hu⟩
    have hCu := hC (x, u) hmem
    have hmax : C ≤ B := le_max_left C 0
    simpa [Real.norm_eq_abs] using le_trans hCu hmax
  have hprob : ∀ m : ℕ, ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k) = 1 := by
    intro m t
    have h := add_pow t (1 - t) m
    rw [show t + (1 - t) = (1 : ℝ) by ring, one_pow] at h
    calc
      ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)
          = ∑ k ∈ Finset.range (m + 1),
              t ^ k * (1 - t) ^ (m - k) * (Nat.choose m k : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        ring
      _ = 1 := h.symm
  have hp_nonneg : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ k : ℕ, 0 ≤ (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k) := by
    intro m t ht k
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
      (pow_nonneg ht1 _)
  have hraw1 : ∀ (m : ℕ), 1 ≤ m → ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1),
        (k : ℝ) * ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
        = (m : ℝ) * t := by
    intro m hm t
    rw [Finset.sum_range_succ']
    rw [show (((0 : ℕ) : ℝ) *
        ((Nat.choose m 0 : ℝ) * t ^ 0 * (1 - t) ^ (m - 0))) = 0 by simp, add_zero]
    have hmain : ∀ k ∈ Finset.range m,
        ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose m (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (m - (k + 1)))
          = (m : ℝ) * t *
            ((Nat.choose (m - 1) k : ℝ) * t ^ k * (1 - t) ^ ((m - 1) - k)) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hm0 : 0 < m := by omega
      have hm_succ : (m - 1).succ = m := Nat.succ_pred_eq_of_pos hm0
      have hchooseNat := Nat.succ_mul_choose_eq (m - 1) k
      rw [hm_succ] at hchooseNat
      have hchooseNat' : (k + 1) * Nat.choose m (k + 1) =
          m * Nat.choose (m - 1) k := by
        rw [Nat.mul_comm (k + 1)]
        simpa [Nat.succ_eq_add_one] using hchooseNat.symm
      have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) =
          (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by
        exact_mod_cast hchooseNat'
      have hexp : m - (k + 1) = (m - 1) - k := by omega
      rw [pow_succ, hexp]
      calc
        ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose m (k + 1) : ℝ) * (t ^ k * t) *
              (1 - t) ^ ((m - 1) - k))
            = (((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ)) *
                (t ^ k * t) * (1 - t) ^ ((m - 1) - k) := by ring
        _ = ((m : ℝ) * (Nat.choose (m - 1) k : ℝ)) *
                (t ^ k * t) * (1 - t) ^ ((m - 1) - k) := by rw [hchoose]
        _ = (m : ℝ) * t *
              ((Nat.choose (m - 1) k : ℝ) * t ^ k *
                (1 - t) ^ ((m - 1) - k)) := by ring
    calc
      ∑ k ∈ Finset.range m,
          ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose m (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (m - (k + 1)))
          = ∑ k ∈ Finset.range m,
              (m : ℝ) * t *
                ((Nat.choose (m - 1) k : ℝ) * t ^ k *
                  (1 - t) ^ ((m - 1) - k)) := by
        exact Finset.sum_congr rfl hmain
      _ = (m : ℝ) * t *
            ∑ k ∈ Finset.range m,
              ((Nat.choose (m - 1) k : ℝ) * t ^ k *
                (1 - t) ^ ((m - 1) - k)) := by
        rw [Finset.mul_sum]
      _ = (m : ℝ) * t := by
        have hrange : Finset.range m = Finset.range ((m - 1) + 1) := by
          congr 1
          omega
        rw [hrange, hprob (m - 1) t, mul_one]
  have hfac2 : ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      ∑ j ∈ Finset.range (m + 1),
        (j : ℝ) * ((j : ℝ) - 1) *
          ((Nat.choose m j : ℝ) * t ^ j * (1 - t) ^ (m - j))
        = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 := by
    intro m hm t
    let F : ℕ → ℝ := fun j =>
      (j : ℝ) * ((j : ℝ) - 1) *
        ((Nat.choose m j : ℝ) * t ^ j * (1 - t) ^ (m - j))
    change ∑ j ∈ Finset.range (m + 1), F j = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2
    calc
      ∑ j ∈ Finset.range (m + 1), F j
          = ∑ k ∈ Finset.range m, F (k + 1) + F 0 :=
        Finset.sum_range_succ' F m
      _ = ∑ k ∈ Finset.range m, F (k + 1) := by
        have hF0 : F 0 = 0 := by simp [F]
        rw [hF0, add_zero]
      _ = ∑ k ∈ Finset.range ((m - 1) + 1), F (k + 1) := by
        have hrm : Finset.range m = Finset.range ((m - 1) + 1) := by
          congr 1
          omega
        rw [hrm]
      _ = ∑ k ∈ Finset.range (m - 1), F ((k + 1) + 1) + F (0 + 1) :=
        Finset.sum_range_succ' (fun k => F (k + 1)) (m - 1)
      _ = ∑ k ∈ Finset.range (m - 1), F ((k + 1) + 1) := by
        have hF1 : F (0 + 1) = 0 := by simp [F]
        rw [hF1, add_zero]
      _ = ∑ k ∈ Finset.range (m - 1),
            (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 *
              ((Nat.choose (m - 2) k : ℝ) * t ^ k *
                (1 - t) ^ ((m - 2) - k)) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkm : k < m - 1 := Finset.mem_range.mp hk
        have hm1eq : m - 1 + 1 = m := by omega
        have hm2eq : m - 2 + 1 = m - 1 := by omega
        have h1 := Nat.add_one_mul_choose_eq (m - 1) (k + 1)
        rw [hm1eq] at h1
        have h2 := Nat.add_one_mul_choose_eq (m - 2) k
        rw [hm2eq] at h2
        have ha : ((k + 1) + 1) * Nat.choose m ((k + 1) + 1) =
            m * Nat.choose (m - 1) (k + 1) := by
          rw [Nat.mul_comm ((k + 1) + 1)]
          exact h1.symm
        have hb : (k + 1) * Nat.choose (m - 1) (k + 1) =
            (m - 1) * Nat.choose (m - 2) k := by
          rw [Nat.mul_comm (k + 1)]
          exact h2.symm
        have hfacNat : ((k + 1) + 1) * (k + 1) * Nat.choose m ((k + 1) + 1) =
            m * (m - 1) * Nat.choose (m - 2) k := by
          calc
            ((k + 1) + 1) * (k + 1) * Nat.choose m ((k + 1) + 1)
                = (k + 1) * (((k + 1) + 1) * Nat.choose m ((k + 1) + 1)) := by ac_rfl
            _ = (k + 1) * (m * Nat.choose (m - 1) (k + 1)) := by rw [ha]
            _ = m * ((k + 1) * Nat.choose (m - 1) (k + 1)) := by ac_rfl
            _ = m * ((m - 1) * Nat.choose (m - 2) k) := by rw [hb]
            _ = m * (m - 1) * Nat.choose (m - 2) k := by rw [Nat.mul_assoc]
        have hfac : ((((k + 1) + 1 : ℕ)) : ℝ) * (((k + 1 : ℕ)) : ℝ) *
              (Nat.choose m ((k + 1) + 1) : ℝ)
            = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) k : ℝ) := by
          exact_mod_cast hfacNat
        have hsubcast : ((((k + 1) + 1 : ℕ)) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        have hexp : m - ((k + 1) + 1) = (m - 2) - k := by omega
        dsimp [F]
        rw [hsubcast, hexp, pow_succ, pow_succ]
        calc
          ((((k + 1) + 1 : ℕ)) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              ((Nat.choose m ((k + 1) + 1) : ℝ) * (t ^ k * t * t) *
                (1 - t) ^ ((m - 2) - k))
              = (((((k + 1) + 1 : ℕ)) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                  (Nat.choose m ((k + 1) + 1) : ℝ)) * (t ^ k * t * t) *
                  (1 - t) ^ ((m - 2) - k) := by ring
          _ = ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) k : ℝ)) *
                  (t ^ k * t * t) * (1 - t) ^ ((m - 2) - k) := by rw [hfac]
          _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 *
                ((Nat.choose (m - 2) k : ℝ) * t ^ k *
                  (1 - t) ^ ((m - 2) - k)) := by ring
      _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 *
            ∑ k ∈ Finset.range (m - 1),
              ((Nat.choose (m - 2) k : ℝ) * t ^ k *
                (1 - t) ^ ((m - 2) - k)) := by
        rw [Finset.mul_sum]
      _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 := by
        have hrm : Finset.range (m - 1) = Finset.range ((m - 2) + 1) := by
          congr 1
          omega
        rw [hrm, hprob (m - 2) t, mul_one]
  have hraw2 : ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1),
        (k : ℝ) ^ 2 *
          ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
        = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2 + (m : ℝ) * t := by
    intro m hm t
    have hm1 : 1 ≤ m := by omega
    calc
      ∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 *
            ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
          = ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) * ((k : ℝ) - 1) *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)) +
                (k : ℝ) *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        ring
      _ = (∑ k ∈ Finset.range (m + 1),
              (k : ℝ) * ((k : ℝ) - 1) *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) +
            (∑ k ∈ Finset.range (m + 1),
              (k : ℝ) *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) := by
        rw [Finset.sum_add_distrib]
      _ = ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2) + (m : ℝ) * t := by
        rw [hfac2 m hm t, hraw1 m hm1 t]
  have hcentScaled : ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1),
        ((k : ℝ) - (m : ℝ) * t) ^ 2 *
          ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
        = (m : ℝ) * t * (1 - t) := by
    intro m hm t
    have hm1 : 1 ≤ m := by omega
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]
      norm_num
    calc
      ∑ k ∈ Finset.range (m + 1),
          ((k : ℝ) - (m : ℝ) * t) ^ 2 *
            ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
          = ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) ^ 2 *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)) +
                (-(2 * (m : ℝ) * t)) *
                  ((k : ℝ) *
                    ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) +
                ((m : ℝ) * t) ^ 2 *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        ring
      _ = (∑ k ∈ Finset.range (m + 1),
              (k : ℝ) ^ 2 *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) +
            (∑ k ∈ Finset.range (m + 1),
              (-(2 * (m : ℝ) * t)) *
                ((k : ℝ) *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)))) +
            (∑ k ∈ Finset.range (m + 1),
              ((m : ℝ) * t) ^ 2 *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (m + 1),
              (k : ℝ) ^ 2 *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) +
            (-(2 * (m : ℝ) * t)) *
              (∑ k ∈ Finset.range (m + 1),
                (k : ℝ) *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) +
            ((m : ℝ) * t) ^ 2 *
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = (m : ℝ) * t * (1 - t) := by
        rw [hraw2 m hm t, hraw1 m hm1 t, hprob m t, hm1cast]
        ring
  have hvar : ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1),
        ((k : ℝ) / (m : ℝ) - t) ^ 2 *
          ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
        = t * (1 - t) / (m : ℝ) := by
    intro m hm t
    have hmne : (m : ℝ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    calc
      ∑ k ∈ Finset.range (m + 1),
          ((k : ℝ) / (m : ℝ) - t) ^ 2 *
            ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
          = ∑ k ∈ Finset.range (m + 1),
              (1 / (m : ℝ) ^ 2) *
                (((k : ℝ) - (m : ℝ) * t) ^ 2 *
                  ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))) := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        field_simp [hmne]
      _ = (1 / (m : ℝ) ^ 2) *
            ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) - (m : ℝ) * t) ^ 2 *
                ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)) := by
        rw [Finset.mul_sum]
      _ = t * (1 - t) / (m : ℝ) := by
        rw [hcentScaled m hm t]
        field_simp [hmne]
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (eps * δ ^ 2))
  let M : ℕ := max N 2
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := le_max_right N 2
  refine ⟨M, hM1, ?_⟩
  intro m hm x t ht
  have hm2 : 2 ≤ m := le_trans hM2 hm
  have hmpos_nat : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hdiv_m : B / (eps * δ ^ 2) < (m : ℝ) := by
    have hNm_le : (N : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (le_max_left N 2) hm
    linarith [hN, hNm_le]
  have hthreshold : B ≤ eps * (m : ℝ) * δ ^ 2 := by
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hδpos)
    have hdenpos : 0 < eps * δ ^ 2 := mul_pos heps hδ2pos
    have := (div_lt_iff₀ hdenpos).mp hdiv_m
    nlinarith
  let P : ℕ → ℝ := fun k =>
    (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)
  let u : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
  have hsum_g :
      (∑ k ∈ Finset.range (m + 1),
          g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k *
            (1 - t) ^ (m - k))
        = ∑ k ∈ Finset.range (m + 1), g (x, u k) * P k := by
    refine Finset.sum_congr rfl ?_
    intro k _hk
    dsimp [P, u]
    ring
  have hdecomp :
      (∑ k ∈ Finset.range (m + 1), g (x, u k) * P k) - g (x, t)
        = ∑ k ∈ Finset.range (m + 1),
            (g (x, u k) - g (x, t)) * P k := by
    have hgt : g (x, t) = ∑ k ∈ Finset.range (m + 1), g (x, t) * P k := by
      rw [← Finset.mul_sum, hprob m t, mul_one]
    calc
      (∑ k ∈ Finset.range (m + 1), g (x, u k) * P k) - g (x, t)
          = (∑ k ∈ Finset.range (m + 1), g (x, u k) * P k) -
              ∑ k ∈ Finset.range (m + 1), g (x, t) * P k := by
        exact congrArg
          (fun z : ℝ => (∑ k ∈ Finset.range (m + 1), g (x, u k) * P k) - z) hgt
      _ = ∑ k ∈ Finset.range (m + 1),
            (g (x, u k) * P k - g (x, t) * P k) := by
        rw [← Finset.sum_sub_distrib]
      _ = ∑ k ∈ Finset.range (m + 1),
            (g (x, u k) - g (x, t)) * P k := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        ring
  have habs_sum_le :
      |(∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k *
              (1 - t) ^ (m - k)) - g (x, t)|
        ≤ ∑ k ∈ Finset.range (m + 1),
            |g (x, u k) - g (x, t)| * P k := by
    calc
      |(∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k *
              (1 - t) ^ (m - k)) - g (x, t)|
          = |∑ k ∈ Finset.range (m + 1),
              (g (x, u k) - g (x, t)) * P k| := by
        rw [hsum_g, hdecomp]
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            |(g (x, u k) - g (x, t)) * P k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (m + 1),
            |g (x, u k) - g (x, t)| * P k := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        rw [abs_mul, abs_of_nonneg (hp_nonneg m t ht k)]
  have hk_interval : ∀ k ∈ Finset.range (m + 1),
      u k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk_le : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    have hk_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
    refine ⟨?_, ?_⟩
    · exact div_nonneg (Nat.cast_nonneg k) (le_of_lt hmpos)
    · exact (div_le_iff₀ hmpos).2 (by simpa using hk_real)
  let good : ℕ → Prop := fun k => |u k - t| < δ
  have hfinsplit : ∀ f : ℕ → ℝ,
      (∑ k ∈ Finset.range (m + 1), f k)
        = (∑ k ∈ (Finset.range (m + 1)).filter good, f k) +
          (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), f k) := by
    intro f
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _hk
    by_cases hk : good k
    · rw [if_pos hk, if_neg (not_not.mpr hk), add_zero]
    · rw [if_neg hk, if_pos hk, zero_add]
  have hgood_each : ∀ k ∈ (Finset.range (m + 1)).filter good,
      |g (x, u k) - g (x, t)| * P k ≤ (eps / 2) * P k := by
    intro k hk
    have hkpair := Finset.mem_filter.mp hk
    have hkrange : k ∈ Finset.range (m + 1) := hkpair.1
    have hgoodk : good k := hkpair.2
    have huk : u k ∈ Set.Icc (0 : ℝ) 1 := hk_interval k hkrange
    have hmem1 : (x, u k) ∈ S := ⟨trivial, huk⟩
    have hmem2 : (x, t) ∈ S := ⟨trivial, ht⟩
    have hdist : dist ((x, u k) : X × ℝ) (x, t) < δ := by
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [Real.dist_eq]
      exact max_lt hδpos hgoodk
    have hcont := hδ (x, u k) hmem1 (x, t) hmem2 hdist
    have hlt : |g (x, u k) - g (x, t)| < eps / 2 := by
      simpa [Real.dist_eq] using hcont
    exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (hp_nonneg m t ht k)
  have hgood_sum_le :
      (∑ k ∈ (Finset.range (m + 1)).filter good,
          |g (x, u k) - g (x, t)| * P k) ≤ eps / 2 := by
    have hleP :
        (∑ k ∈ (Finset.range (m + 1)).filter good, P k) ≤ 1 := by
      have hsub : (Finset.range (m + 1)).filter good ⊆ Finset.range (m + 1) :=
        Finset.filter_subset _ _
      calc
        (∑ k ∈ (Finset.range (m + 1)).filter good, P k)
            ≤ ∑ k ∈ Finset.range (m + 1), P k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro k _hk _hnot
          exact hp_nonneg m t ht k
        _ = 1 := hprob m t
    calc
      (∑ k ∈ (Finset.range (m + 1)).filter good,
          |g (x, u k) - g (x, t)| * P k)
          ≤ ∑ k ∈ (Finset.range (m + 1)).filter good,
              (eps / 2) * P k := by
        apply Finset.sum_le_sum
        exact hgood_each
      _ = (eps / 2) *
            ∑ k ∈ (Finset.range (m + 1)).filter good, P k := by
        rw [Finset.mul_sum]
      _ ≤ (eps / 2) * 1 := by
        exact mul_le_mul_of_nonneg_left hleP (by linarith)
      _ = eps / 2 := mul_one _
  have hbad_each : ∀ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
      |g (x, u k) - g (x, t)| * P k ≤ (2 * B) * P k := by
    intro k hk
    have hkpair := Finset.mem_filter.mp hk
    have hkrange : k ∈ Finset.range (m + 1) := hkpair.1
    have hgu : |g (x, u k)| ≤ B := hBbound x (u k) (hk_interval k hkrange)
    have hgtb : |g (x, t)| ≤ B := hBbound x t ht
    have htri : |g (x, u k) - g (x, t)| ≤ |g (x, u k)| + |g (x, t)| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (g (x, u k)) (-g (x, t))
    have hdiff_le : |g (x, u k) - g (x, t)| ≤ 2 * B := by linarith
    exact mul_le_mul_of_nonneg_right hdiff_le (hp_nonneg m t ht k)
  have hbad_abs_le_2B :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
          |g (x, u k) - g (x, t)| * P k)
        ≤ (2 * B) *
          ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), P k := by
    calc
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
          |g (x, u k) - g (x, t)| * P k)
          ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
              (2 * B) * P k := by
        apply Finset.sum_le_sum
        exact hbad_each
      _ = (2 * B) *
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), P k := by
        rw [Finset.mul_sum]
  have hbadP_var :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), P k)
        ≤ (1 / δ ^ 2) * (t * (1 - t) / (m : ℝ)) := by
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hδpos)
    have hP_each : ∀ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
        P k ≤ (1 / δ ^ 2) * (((u k - t) ^ 2) * P k) := by
      intro k hk
      have hkpair := Finset.mem_filter.mp hk
      have hbadk : ¬good k := hkpair.2
      have hδle : δ ≤ |u k - t| := not_lt.mp hbadk
      have hsq_abs : δ ^ 2 ≤ |u k - t| ^ 2 := by
        have hδnonneg : 0 ≤ δ := le_of_lt hδpos
        nlinarith [sq_nonneg (|u k - t| - δ)]
      have hsq : δ ^ 2 ≤ (u k - t) ^ 2 := by
        simpa [sq_abs] using hsq_abs
      have hmul : δ ^ 2 * P k ≤ (u k - t) ^ 2 * P k :=
        mul_le_mul_of_nonneg_right hsq (hp_nonneg m t ht k)
      calc
        P k = (1 / δ ^ 2) * (δ ^ 2 * P k) := by
          field_simp [ne_of_gt hδ2pos]
        _ ≤ (1 / δ ^ 2) * ((u k - t) ^ 2 * P k) := by
          exact mul_le_mul_of_nonneg_left hmul
            (div_nonneg zero_le_one (sq_nonneg δ))
    calc
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), P k)
          ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
              (1 / δ ^ 2) * (((u k - t) ^ 2) * P k) := by
        apply Finset.sum_le_sum
        exact hP_each
      _ = (1 / δ ^ 2) *
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
              ((u k - t) ^ 2) * P k := by
        rw [Finset.mul_sum]
      _ ≤ (1 / δ ^ 2) *
            ∑ k ∈ Finset.range (m + 1), ((u k - t) ^ 2) * P k := by
        apply mul_le_mul_of_nonneg_left
        · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro k _hkrange _hknot
          exact mul_nonneg (sq_nonneg _) (hp_nonneg m t ht k)
        · exact div_nonneg zero_le_one (sq_nonneg δ)
      _ = (1 / δ ^ 2) * (t * (1 - t) / (m : ℝ)) := by
        congr 1
        simpa [u, P] using hvar m hm2 t
  have hbad_abs_eps :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
          |g (x, u k) - g (x, t)| * P k) ≤ eps / 2 := by
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hδpos)
    have htprod : t * (1 - t) ≤ (1 / 4 : ℝ) := by
      nlinarith [sq_nonneg (t - (1 / 2 : ℝ))]
    have hvar_le : t * (1 - t) / (m : ℝ) ≤ (1 / 4) / (m : ℝ) :=
      div_le_div_of_nonneg_right htprod (le_of_lt hmpos)
    calc
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
          |g (x, u k) - g (x, t)| * P k)
          ≤ (2 * B) *
              ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k), P k :=
        hbad_abs_le_2B
      _ ≤ (2 * B) * ((1 / δ ^ 2) * (t * (1 - t) / (m : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hbadP_var (by linarith [hB0])
      _ ≤ (2 * B) * ((1 / δ ^ 2) * ((1 / 4) / (m : ℝ))) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hvar_le
            (div_nonneg zero_le_one (sq_nonneg δ))
        · linarith [hB0]
      _ = B / (2 * (m : ℝ) * δ ^ 2) := by
        field_simp [hmne, ne_of_gt hδ2pos]
        ring
      _ ≤ eps / 2 := by
        have hdenpos : 0 < 2 * (m : ℝ) * δ ^ 2 := by
          have hprodpos : 0 < (m : ℝ) * δ ^ 2 := mul_pos hmpos hδ2pos
          linarith
        rw [div_le_iff₀ hdenpos]
        calc
          B ≤ eps * (m : ℝ) * δ ^ 2 := hthreshold
          _ = eps / 2 * (2 * (m : ℝ) * δ ^ 2) := by ring
  calc
    |(∑ k ∈ Finset.range (m + 1),
          g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k *
            (1 - t) ^ (m - k)) - g (x, t)|
        ≤ ∑ k ∈ Finset.range (m + 1),
            |g (x, u k) - g (x, t)| * P k := habs_sum_le
    _ = (∑ k ∈ (Finset.range (m + 1)).filter good,
            |g (x, u k) - g (x, t)| * P k) +
          (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬good k),
            |g (x, u k) - g (x, t)| * P k) :=
      hfinsplit (fun k => |g (x, u k) - g (x, t)| * P k)
    _ ≤ eps / 2 + eps / 2 := add_le_add hgood_sum_le hbad_abs_eps
    _ = eps := by ring
  /- @proof-region region.target-node.session.a67e63126e8f5255 end -/

end Statlib.Imported

