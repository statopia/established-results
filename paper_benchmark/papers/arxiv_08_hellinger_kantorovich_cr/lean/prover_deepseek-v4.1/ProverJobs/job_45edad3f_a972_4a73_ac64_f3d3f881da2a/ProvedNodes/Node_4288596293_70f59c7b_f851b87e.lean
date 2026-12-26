import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_799266448_34a8722b_f8668720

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
theorem uniform_bernstein_derivative_error_70f59c7b : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (g : X × ℝ → ℝ)
    (hdiff : ∀ (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun s : ℝ => g (x, s)) t)
    (hderivcont : ContinuousOn
      (fun p : X × ℝ => deriv (fun s : ℝ => g (p.1, s)) p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    (eps : ℝ) (heps : 0 < eps),
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (m : ℕ), M ≤ m → ∀ (x : X) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 →
        |deriv (fun s : ℝ =>
            ∑ k ∈ Finset.range (m + 1),
              g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
                s ^ k * (1 - s) ^ (m - k)) t -
          deriv (fun s : ℝ => g (x, s)) t| ≤ eps := by
  /- @proof-region region.target-node.session.cfcdc6b8337b2cb6 begin -/
  intro X _ _ _ g hdiff hderivcont eps heps
  have hA_bdd : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : X) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      |deriv (fun s : ℝ => g (x, s)) u| ≤ A := by
    have hK : IsCompact ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hderivcont
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro x u hu
    have hmem : (x, u) ∈ (Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1 := by simp [hu]
    have hb := hC (x, u) hmem
    have hb' : ‖deriv (fun s : ℝ => g (x, s)) u‖ ≤ max C 0 :=
      le_trans hb (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hb'
  have huc : ∃ δ : ℝ, 0 < δ ∧ ∀ (x : X) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → |u - v| ≤ δ →
        |deriv (fun s : ℝ => g (x, s)) u - deriv (fun s : ℝ => g (x, s)) v| ≤ eps / 2 := by
    have hK : IsCompact ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ.prod isCompact_Icc
    have hunif : UniformContinuousOn
        (fun p : X × ℝ => deriv (fun s : ℝ => g (p.1, s)) p.2)
        ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) :=
      IsCompact.uniformContinuousOn_of_continuous hK hderivcont
    obtain ⟨η, hηpos, hη⟩ :=
      (Metric.uniformContinuousOn_iff.mp hunif) (eps / 2) (half_pos heps)
    refine ⟨η / 2, half_pos hηpos, ?_⟩
    intro x u v hu hv huv
    have hp : (x, u) ∈ (Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1 := by simp [hu]
    have hq : (x, v) ∈ (Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1 := by simp [hv]
    have hdist : dist (x, u) (x, v) < η := by
      have hreal : |u - v| < η := lt_of_le_of_lt huv (by linarith)
      simpa [Real.dist_eq] using hreal
    have hd := hη (x, u) hp (x, v) hq hdist
    simpa [Real.dist_eq] using le_of_lt hd
  obtain ⟨A, hA0, hAbdd⟩ := hA_bdd
  obtain ⟨δ, hδpos, hucδ⟩ := huc
  obtain ⟨N1, hN1⟩ := exists_nat_gt (20 * A / (eps * δ ^ 2))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / δ)
  let M : ℕ := max 1 (max N1 N2)
  refine ⟨M, le_max_left 1 (max N1 N2), ?_⟩
  intro m hm x t ht
  have hm1 : 1 ≤ m :=
    le_trans (le_max_left 1 (max N1 N2)) hm
  have hmN1 : N1 ≤ m :=
    le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 (max N1 N2))) hm
  have hmN2 : N2 ≤ m :=
    le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 (max N1 N2))) hm
  have hmR : (0 : ℝ) < (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hm_gt1 : 20 * A / (eps * δ ^ 2) < (m : ℝ) :=
    lt_of_lt_of_le hN1 (by exact_mod_cast hmN1)
  have hm_gt2 : 2 / δ < (m : ℝ) :=
    lt_of_lt_of_le hN2 (by exact_mod_cast hmN2)
  have hm_inv : 1 / (m : ℝ) ≤ δ / 2 := by
    have hprod : 2 < (m : ℝ) * δ := by
      have := (div_lt_iff₀ hδpos).mp hm_gt2
      linarith
    rw [div_le_iff₀ hmR]
    nlinarith [hprod]
  have h_step :
      |deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t -
        deriv (fun s : ℝ => g (x, s)) t| ≤
        eps / 2 + 10 * A / ((m : ℝ) * δ ^ 2) := by
    let a : ℕ → ℝ := fun k => g (x, (k : ℝ) / (m : ℝ))
    let P : Polynomial ℝ :=
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * bernsteinPolynomial ℝ m k
    have hfun : (fun s : ℝ =>
        ∑ k ∈ Finset.range (m + 1),
          g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
            s ^ k * (1 - s) ^ (m - k)) =
        fun s : ℝ => Polynomial.eval s P := by
      funext s
      simp [P, a, bernsteinPolynomial, Polynomial.eval_finset_sum,
        mul_assoc, mul_left_comm, mul_comm]
    have hBderiv :
        deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t =
        Polynomial.eval t (Polynomial.derivative P) := by
      rw [hfun]
      exact (Polynomial.hasDerivAt P t).deriv
    have hb_eval (n k : ℕ) :
        Polynomial.eval t (bernsteinPolynomial ℝ n k) =
          (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k) := by
      simp [bernsteinPolynomial, mul_assoc]
    let B : ℕ → ℝ := fun k => Polynomial.eval t (bernsteinPolynomial ℝ (m - 1) k)
    have hBm : B m = 0 := by
      dsimp [B]
      have hlt : m - 1 < m := by omega
      have hzero := congrArg (Polynomial.eval t)
        (bernsteinPolynomial.eq_zero_of_lt (R := ℝ) (n := m - 1) (ν := m) hlt)
      simpa using hzero
    have hderiv_raw : Polynomial.eval t (Polynomial.derivative P) =
        (m : ℝ) * ∑ k ∈ Finset.range m,
            (a (k + 1) * B k - a (k + 1) * B (k + 1)) -
          (m : ℝ) * a 0 * B 0 := by
      dsimp [P]
      rw [Finset.sum_range_succ']
      simp [Polynomial.derivative_add, Polynomial.derivative_mul,
        bernsteinPolynomial.derivative_zero, bernsteinPolynomial.derivative_succ,
        Polynomial.eval_finset_sum, Finset.mul_sum, sub_eq_add_neg,
        mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm]
      dsimp [B]
    have hPderiv : Polynomial.eval t (Polynomial.derivative P) =
        (m : ℝ) * ∑ k ∈ Finset.range m,
          (a (k + 1) - a k) * (Nat.choose (m - 1) k : ℝ) *
            t ^ k * (1 - t) ^ (m - 1 - k) := by
      have hshift :
          (∑ k ∈ Finset.range m, a (k + 1) * B (k + 1)) =
            (∑ k ∈ Finset.range m, a k * B k) + a m * B m - a 0 * B 0 := by
        have h1 := Finset.sum_range_succ' (fun k : ℕ => a k * B k) m
        have h2 := Finset.sum_range_succ (fun k : ℕ => a k * B k) m
        linarith
      have hsum2 :
          (∑ k ∈ Finset.range m, a (k + 1) * B (k + 1)) =
            (∑ k ∈ Finset.range m, a k * B k) - a 0 * B 0 := by
        rw [hshift, hBm]
        ring
      have hL :
          (m : ℝ) * ∑ k ∈ Finset.range m,
              (a (k + 1) * B k - a (k + 1) * B (k + 1)) -
            (m : ℝ) * a 0 * B 0 =
          (m : ℝ) * ∑ k ∈ Finset.range m, (a (k + 1) - a k) * B k := by
        rw [Finset.sum_sub_distrib, hsum2]
        have hR :
            (∑ k ∈ Finset.range m, (a (k + 1) - a k) * B k) =
              (∑ k ∈ Finset.range m, a (k + 1) * B k) -
                (∑ k ∈ Finset.range m, a k * B k) := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib]
        rw [hR]
        ring
      rw [hderiv_raw, hL]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [B]
      rw [hb_eval]
      ring
    have hcont : ContinuousOn (fun s : ℝ => g (x, s)) (Set.Icc (0 : ℝ) 1) := by
      intro u hu
      exact (hdiff x u hu).continuousAt.continuousWithinAt
    have hξ_exists : ∀ k : Fin m,
        ∃ ξ : ℝ,
          ξ ∈ Set.Ioo ((k.val : ℝ) / (m : ℝ))
            ((((k.val + 1 : ℕ) : ℝ)) / (m : ℝ)) ∧
          deriv (fun s : ℝ => g (x, s)) ξ =
            (m : ℝ) * (a (k.val + 1) - a k.val) := by
      intro k
      let u : ℝ := (k.val : ℝ) / (m : ℝ)
      let v : ℝ := ((k.val + 1 : ℕ) : ℝ) / (m : ℝ)
      have hlt : u < v := by
        dsimp [u, v]
        apply div_lt_div_of_pos_right _ hmR
        exact_mod_cast Nat.lt_succ_self k.val
      have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hmR.le
      have hv1 : v ≤ 1 := by
        dsimp [v]
        rw [div_le_iff₀ hmR]
        have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt k.isLt
        linarith
      have hsub : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1 := by
        intro z hz
        exact ⟨le_trans hu0 hz.1, le_trans hz.2 hv1⟩
      have hdiff_ab : DifferentiableOn ℝ (fun s : ℝ => g (x, s)) (Set.Ioo u v) := by
        intro z hz
        have hzI : z ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
        exact (hdiff x z hzI).differentiableWithinAt
      obtain ⟨ξ, hξmem, hξeq⟩ :=
        exists_deriv_eq_slope (fun s : ℝ => g (x, s)) hlt (hcont.mono hsub) hdiff_ab
      refine ⟨ξ, by simpa [u, v] using hξmem, ?_⟩
      have hvu : v - u = 1 / (m : ℝ) := by
        dsimp [u, v]
        field_simp [ne_of_gt hmR]
        push_cast
        ring
      have hξ' : deriv (fun s : ℝ => g (x, s)) ξ =
          (m : ℝ) * ((fun s : ℝ => g (x, s)) v - (fun s : ℝ => g (x, s)) u) := by
        rw [hξeq, hvu]
        field_simp [ne_of_gt hmR]
      have huv : (fun s : ℝ => g (x, s)) v - (fun s : ℝ => g (x, s)) u =
          a (k.val + 1) - a k.val := by
        dsimp [u, v, a]
      simpa [huv] using hξ'
    choose ξ hξI hξderiv using hξ_exists
    let w : Fin m → ℝ := fun k =>
      (Nat.choose (m - 1) k.val : ℝ) * t ^ k.val * (1 - t) ^ (m - 1 - k.val)
    have ht0 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hw_nonneg : ∀ k : Fin m, 0 ≤ w k := by
      intro k
      dsimp [w]
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg ((m - 1).choose k.val)) (pow_nonneg ht0 k.val))
        (pow_nonneg h1t (m - 1 - k.val))
    have hweight_range :
        (∑ k ∈ Finset.range m,
          (Nat.choose (m - 1) k : ℝ) * t ^ k * (1 - t) ^ (m - 1 - k)) = 1 := by
      have hpoly := congrArg (Polynomial.eval t) (bernsteinPolynomial.sum ℝ (m - 1))
      simpa [Polynomial.eval_finset_sum, hb_eval, Nat.sub_add_cancel hm1] using hpoly
    have hweight_sum : (∑ k : Fin m, w k) = 1 := by
      have hfin := Fin.sum_univ_eq_sum_range
        (f := fun k : ℕ => (Nat.choose (m - 1) k : ℝ) * t ^ k * (1 - t) ^ (m - 1 - k))
        (n := m)
      exact hfin.trans hweight_range
    have hBderiv_fin :
        deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t =
        ∑ k : Fin m, deriv (fun s : ℝ => g (x, s)) (ξ k) * w k := by
      have hconv :
          (∑ k ∈ Finset.range m,
            (a (k + 1) - a k) * (Nat.choose (m - 1) k : ℝ) *
              t ^ k * (1 - t) ^ (m - 1 - k)) =
          ∑ k : Fin m,
            (a (k.val + 1) - a k.val) * (Nat.choose (m - 1) k.val : ℝ) *
              t ^ k.val * (1 - t) ^ (m - 1 - k.val) :=
        (Fin.sum_univ_eq_sum_range
          (f := fun k : ℕ =>
            (a (k + 1) - a k) * (Nat.choose (m - 1) k : ℝ) *
              t ^ k * (1 - t) ^ (m - 1 - k)) (n := m)).symm
      rw [hBderiv, hPderiv, hconv]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [w]
      rw [show (m : ℝ) * ((a (k.val + 1) - a k.val) *
            (Nat.choose (m - 1) k.val : ℝ) * t ^ k.val *
              (1 - t) ^ (m - 1 - k.val)) =
          (m : ℝ) * (a (k.val + 1) - a k.val) *
            ((Nat.choose (m - 1) k.val : ℝ) * t ^ k.val *
              (1 - t) ^ (m - 1 - k.val)) by ring]
      rw [← hξderiv k]
    have hDsum :
        (∑ k : Fin m, deriv (fun s : ℝ => g (x, s)) t * w k) =
          deriv (fun s : ℝ => g (x, s)) t := by
      rw [← Finset.mul_sum, hweight_sum, mul_one]
    have hderiv_error :
        deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t -
          deriv (fun s : ℝ => g (x, s)) t =
        ∑ k : Fin m,
          (deriv (fun s : ℝ => g (x, s)) (ξ k) -
            deriv (fun s : ℝ => g (x, s)) t) * w k := by
      calc
        deriv (fun s : ℝ =>
            ∑ k ∈ Finset.range (m + 1),
              g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
                s ^ k * (1 - s) ^ (m - k)) t -
            deriv (fun s : ℝ => g (x, s)) t =
            (∑ k : Fin m, deriv (fun s : ℝ => g (x, s)) (ξ k) * w k) -
              (∑ k : Fin m, deriv (fun s : ℝ => g (x, s)) t * w k) := by
          rw [hBderiv_fin, hDsum]
        _ = ∑ k : Fin m,
              (deriv (fun s : ℝ => g (x, s)) (ξ k) * w k -
                deriv (fun s : ℝ => g (x, s)) t * w k) := by
          rw [Finset.sum_sub_distrib]
        _ = ∑ k : Fin m,
              (deriv (fun s : ℝ => g (x, s)) (ξ k) -
                deriv (fun s : ℝ => g (x, s)) t) * w k := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    have habs_error :
        |deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t -
          deriv (fun s : ℝ => g (x, s)) t| ≤
        ∑ k : Fin m,
          |deriv (fun s : ℝ => g (x, s)) (ξ k) -
            deriv (fun s : ℝ => g (x, s)) t| * w k := by
      rw [hderiv_error]
      calc
        |∑ k : Fin m,
            (deriv (fun s : ℝ => g (x, s)) (ξ k) -
              deriv (fun s : ℝ => g (x, s)) t) * w k| ≤
            ∑ k : Fin m,
              |(deriv (fun s : ℝ => g (x, s)) (ξ k) -
                deriv (fun s : ℝ => g (x, s)) t) * w k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin m,
              |deriv (fun s : ℝ => g (x, s)) (ξ k) -
                deriv (fun s : ℝ => g (x, s)) t| * w k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
    have hgrid_step : ∀ k : ℕ,
        ((((k + 1 : ℕ) : ℝ)) / (m : ℝ)) - ((k : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by
      intro k
      field_simp [ne_of_gt hmR]
      push_cast
      ring
    have hpoint : ∀ k : Fin m,
        |deriv (fun s : ℝ => g (x, s)) (ξ k) -
            deriv (fun s : ℝ => g (x, s)) t| * w k ≤
          if |ξ k - t| ≤ δ then (eps / 2) * w k else (2 * A) * w k := by
      intro k
      have hkI := hξI k
      have hk0 : 0 ≤ (k.val : ℝ) / (m : ℝ) :=
        div_nonneg (Nat.cast_nonneg k.val) hmR.le
      have hk1 : (((k.val + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
        rw [div_le_iff₀ hmR]
        have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt k.isLt
        linarith
      have hξ01 : ξ k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hk0 (le_of_lt hkI.1), le_trans (le_of_lt hkI.2) hk1⟩
      by_cases hgood : |ξ k - t| ≤ δ
      · rw [if_pos hgood]
        have hdiff :
            |deriv (fun s : ℝ => g (x, s)) (ξ k) -
              deriv (fun s : ℝ => g (x, s)) t| ≤ eps / 2 :=
          hucδ x (ξ k) t hξ01 ht hgood
        exact mul_le_mul_of_nonneg_right hdiff (hw_nonneg k)
      · rw [if_neg hgood]
        have hDξ := hAbdd x (ξ k) hξ01
        have hDt := hAbdd x t ht
        have hdiff :
            |deriv (fun s : ℝ => g (x, s)) (ξ k) -
              deriv (fun s : ℝ => g (x, s)) t| ≤ 2 * A := by
          rw [sub_eq_add_neg]
          calc
            |deriv (fun s : ℝ => g (x, s)) (ξ k) +
                -deriv (fun s : ℝ => g (x, s)) t| ≤
                |deriv (fun s : ℝ => g (x, s)) (ξ k)| +
                  |-deriv (fun s : ℝ => g (x, s)) t| := abs_add_le _ _
            _ = |deriv (fun s : ℝ => g (x, s)) (ξ k)| +
                  |deriv (fun s : ℝ => g (x, s)) t| := by rw [abs_neg]
            _ ≤ A + A := add_le_add hDξ hDt
            _ = 2 * A := by ring
        exact mul_le_mul_of_nonneg_right hdiff (hw_nonneg k)
    have hsum_bound :
        (∑ k : Fin m,
          |deriv (fun s : ℝ => g (x, s)) (ξ k) -
            deriv (fun s : ℝ => g (x, s)) t| * w k) ≤
        ∑ k : Fin m,
          if |ξ k - t| ≤ δ then (eps / 2) * w k else (2 * A) * w k :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    have hsplit :
        (∑ k : Fin m,
          if |ξ k - t| ≤ δ then (eps / 2) * w k else (2 * A) * w k) =
        (∑ k : Fin m, if |ξ k - t| ≤ δ then (eps / 2) * w k else 0) +
        (∑ k : Fin m, if |ξ k - t| ≤ δ then 0 else (2 * A) * w k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hg : |ξ k - t| ≤ δ <;> simp [hg]
    have hgood_bound :
        (∑ k : Fin m, if |ξ k - t| ≤ δ then (eps / 2) * w k else 0) ≤ eps / 2 := by
      calc
        (∑ k : Fin m, if |ξ k - t| ≤ δ then (eps / 2) * w k else 0) ≤
            ∑ k : Fin m, (eps / 2) * w k := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hg : |ξ k - t| ≤ δ
          · rw [if_pos hg]
          · rw [if_neg hg]
            exact mul_nonneg (le_of_lt (half_pos heps)) (hw_nonneg k)
        _ = eps / 2 := by
          rw [← Finset.mul_sum, hweight_sum, mul_one]
    have htail_cond : ∀ k : Fin m,
        |ξ k - t| > δ → |((k.val : ℝ) / (m : ℝ)) - t| > δ / 2 := by
      intro k hbad
      have hx := hξI k
      have hstep := hgrid_step k.val
      have hdist_lt : |ξ k - (k.val : ℝ) / (m : ℝ)| < 1 / (m : ℝ) := by
        have hnonneg : 0 ≤ ξ k - (k.val : ℝ) / (m : ℝ) :=
          le_of_lt (sub_pos.mpr hx.1)
        rw [abs_of_nonneg hnonneg]
        have hlt : ξ k - (k.val : ℝ) / (m : ℝ) <
            (((k.val + 1 : ℕ) : ℝ) / (m : ℝ)) -
              ((k.val : ℝ) / (m : ℝ)) :=
          sub_lt_sub_right hx.2 _
        rwa [hstep] at hlt
      have htri : |ξ k - t| ≤
          |ξ k - (k.val : ℝ) / (m : ℝ)| + |((k.val : ℝ) / (m : ℝ)) - t| := by
        have hrewrite : ξ k - t =
            (ξ k - (k.val : ℝ) / (m : ℝ)) +
              (((k.val : ℝ) / (m : ℝ)) - t) := by ring
        rw [hrewrite]
        exact abs_add_le _ _
      have hleinv : |ξ k - (k.val : ℝ) / (m : ℝ)| ≤ δ / 2 :=
        le_trans (le_of_lt hdist_lt) hm_inv
      linarith
    have hbad_weight_le :
        (∑ k : Fin m, if |ξ k - t| ≤ δ then 0 else w k) ≤
        ∑ k : Fin m,
          if |((k.val : ℝ) / (m : ℝ)) - t| > δ / 2 then w k else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hgood : |ξ k - t| ≤ δ
      · rw [if_pos hgood]
        split_ifs
        · exact hw_nonneg k
        · exact le_rfl
      · rw [if_neg hgood]
        have hbad : |ξ k - t| > δ := lt_of_not_ge hgood
        have htail := htail_cond k hbad
        rw [if_pos htail]
    have htail_bound :=
      binomial_tail_weight_bound_34a8722b m hm1 t ht0 ht.2 δ hδpos
    have hbad_weight_bound :
        (∑ k : Fin m, if |ξ k - t| ≤ δ then 0 else w k) ≤
          5 / ((m : ℝ) * δ ^ 2) := by
      refine le_trans hbad_weight_le ?_
      simpa [w] using htail_bound
    have hbad_part :
        (∑ k : Fin m,
          if |ξ k - t| ≤ δ then 0 else (2 * A) * w k) ≤
          2 * A * (∑ k : Fin m, if |ξ k - t| ≤ δ then 0 else w k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      by_cases hg : |ξ k - t| ≤ δ <;> simp [hg]
    have hbad_part_bound :
        (∑ k : Fin m,
          if |ξ k - t| ≤ δ then 0 else (2 * A) * w k) ≤
          2 * A * (5 / ((m : ℝ) * δ ^ 2)) := by
      refine le_trans hbad_part ?_
      exact mul_le_mul_of_nonneg_left hbad_weight_bound (by nlinarith [hA0])
    calc
      |deriv (fun s : ℝ =>
          ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) *
              s ^ k * (1 - s) ^ (m - k)) t -
        deriv (fun s : ℝ => g (x, s)) t| ≤
          ∑ k : Fin m,
            |deriv (fun s : ℝ => g (x, s)) (ξ k) -
              deriv (fun s : ℝ => g (x, s)) t| * w k := habs_error
      _ ≤ ∑ k : Fin m,
            if |ξ k - t| ≤ δ then (eps / 2) * w k else (2 * A) * w k := hsum_bound
      _ = (∑ k : Fin m, if |ξ k - t| ≤ δ then (eps / 2) * w k else 0) +
          (∑ k : Fin m, if |ξ k - t| ≤ δ then 0 else (2 * A) * w k) := hsplit
      _ ≤ eps / 2 + 2 * A * (5 / ((m : ℝ) * δ ^ 2)) :=
          add_le_add hgood_bound hbad_part_bound
      _ = eps / 2 + 10 * A / ((m : ℝ) * δ ^ 2) := by ring
  have hsmall : 10 * A / ((m : ℝ) * δ ^ 2) ≤ eps / 2 := by
    have hden0 : 0 < eps * δ ^ 2 := mul_pos heps (pow_pos hδpos 2)
    have hprod : 20 * A < (m : ℝ) * (eps * δ ^ 2) :=
      (div_lt_iff₀ hden0).mp hm_gt1
    have hden : 0 < (m : ℝ) * δ ^ 2 := mul_pos hmR (pow_pos hδpos 2)
    rw [div_le_iff₀ hden]
    nlinarith [hprod]
  linarith
  /- @proof-region region.target-node.session.cfcdc6b8337b2cb6 end -/

end Statlib.Imported

